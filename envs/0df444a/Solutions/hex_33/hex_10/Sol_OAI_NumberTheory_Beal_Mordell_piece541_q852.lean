-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece541_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:44:05.09657+00:00
-- url     : https://prove2.me/submissions/7819a435-3491-4ce4-a380-c6a18f8d7fa8

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_0a.hex_3d.Def_OAIQ852BL006
import Definitions.hex_6b.hex_8b.Def_OAIQ852BL009
import Theorems.hex_f1.hex_aa.Thm_OAI_NumberTheory_Beal_Mordell_Check_fast_eq_q852
import Theorems.hex_5d.hex_75.Thm_OAI_NumberTheory_Beal_Mordell_Check_sound_q852

section
-- module Solutions.OAIQ852BL.Beal_Mordell_Certificate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Certificate

Kernel-checked proof of the finite exclusion. Each large integer literal
below is a tape of witness data for a piece of the search. We rely on Lean
kernel reduction on naturals. Each piece certifies that the optimized
checker returned exactly 1 (success) on its interval and tape: this proof
of equality is just reflexivity.

The Python in the comment is for reproducibility of the data; **not**
used by Lean and **not** needed to trust the proof.

### How the data was found (explanation only)

The checker proofs don't depend on any of this. To find a witness for a
form, exponent, and line information (if applicable), the idea is:

* Look for a projective root of the cubic mod T (respecting the line
  mod 3 when supplied). Use Newton lifting. For a simple starting value,
  use coordinates adapted to the Hessian, which should have rank one
  mod |z|: take a basis v,w with H(v) a unit and w in the kernel.
  One can then expect F(v+xw) to look quite linear mod |z|. If 3 divides
  z, divide out a 3 and use the line for any ambiguity.
* Take the lattice of vectors aligned with the root mod T (mod T/3 if
  divisible by 3). We choose a short vector in the lattice in a suitable
  metric via binary lattice reduction, and take the primitive part.
  This is to trade off good archimedean behavior against large gcd of
  F with T (still giving a good lower bound on the determinant).
* For a radial witness, use the same positive metric as in Reduction.
  For angular witnesses targeting L < H(t) ≤ U, seek vectors near each
  real projective root r. Heuristic: write x = h(r,p), y = det(p,r).
  By the bracket and syzygy,

      H(p) = (x² − z y²) / H(r),
      F(p)² = y² (3 x² + z y²)² / H(r)³.

  Near r, dividing the left side of the angular test inequality by
  2 H(p)² gives approximately

      (T² x² + 9 U L² y²) / H(r).

  Thus a natural metric for the shortest-vector call. Limit the band
  width by trial and error, to have the checks pass.
-/

/-
Python 3.10+. Prints the section between BEGIN/END markers below.

from math import gcd, isqrt

TOP = 93750000000
DIRS = ((1,0), (0,1), (1,1), (1,-1))
BIAS = 2**19

def add(p, n, q):
    return p[0] + n*q[0], p[1] + n*q[1]

def det(p, q):
    return p[0]*q[1] - p[1]*q[0]

def dehom(p):
    x, y = p
    n = gcd(x, y) * (-1 if x < 0 else 1)
    return x//n, y//n

def gauss(p, q, dot):
    # Shorten q by p; repeat until reduced.
    a, b, c = dot(p,p), dot(p,q), dot(q,q)
    for _ in range(1000):
        if a > c:
            a, c, p, q = c, a, q, p
        if 2*abs(b) <= a:
            return p, q
        k = (2*b + a) // (2*a)
        q = add(q, -k, p)
        c += k*(k*a - 2*b)
        b -= k*a
    raise ValueError("reduction")

def lattice(Z, F, dot, T, line):
    # Find F(v + Xw) = 0 mod T. Adapt the basis to make this easy.
    v = next((1,y) for y in range(Z) if gcd(Z, dot((1,y), (1,y))) == 1)
    k = dot(v,(0,1))*pow(dot(v,v), -1, Z) % Z
    w = add((0,1), -k, v)
    g = gcd(Z,3)
    # Interpolate F(v + Xw)/g. Then linear start and Newton lift.
    a, d = F(v)//g, F(w)//g
    plus, minus = F(add(v,1,w))//g, F(add(v,-1,w))//g
    b, c = (plus-minus)//2 - d, (plus+minus)//2 - a
    s = Z//g
    x = -a*pow(b, -1, s) % s
    if line and s % 3:
        x = next(t for t in range(x,3*s,s) if det(add(v,t,w), line) % 3 == 0)
        s *= 3
    while s < T//g:
        # All prime factors now present.
        s = gcd(s*s, T//g)
        deriv = b + x*(2*c + x*3*d)
        x = (x - (a+x*(b+x*(c+x*d)))*pow(deriv, -1, s)) % s
    return add(v,x,w), add((0,0),s,w)

def roots(a,b,c,d,z):
    # Integer approximations to real roots used to aim witnesses.
    D = 2**180
    if a == 0:
        yield (1,0)
        if z < 0:
            v = isqrt((9*c*c - 12*b*d)*D*D)
            yield (-3*c*D-v, 6*b*D)
            yield (-3*c*D+v, 6*b*D)
        return
    extrema = []
    if z < 0:
        v = isqrt((b*b - a*c)*D*D)
        extrema = [(-b*D-v)//a, (-b*D+v)//a]
    stop = (2 + 3*b + 3*abs(c) + abs(d))*D
    b,c,d = 3*b*D, 3*c*D**2, d*D**3
    up = True
    for lo,hi in zip([-stop]+extrema, extrema+[stop]):
        while hi-lo > 1:
            x = (lo+hi)//2
            if (d+x*(c+x*(b+x*a)) >= 0) == up:
                hi = x
            else:
                lo = x
        yield (hi,D)
        up = not up

def solve(tape, z, roots, F, dot, m, T, line):
    Z, weight = abs(z), z + abs(z)

    def metric(r,s,t):
        return lambda p,q: s*dot(p,r)*dot(q,r) + t*det(p,r)*det(q,r)

    radial_metric = dot if z < 0 else metric(roots[0], 1, z)
    p,q = gauss(*lattice(Z, F, dot, T, line), radial_metric)

    def stats(v):
        f,h = F(v), dot(v,v)
        k = 1 if line and det(v,line) % 3 == 0 else 3
        n = gcd(T,f)
        return f,h, n//gcd(n, 3*(k*h)**m), h**3 + weight*f*f

    def emit(b, vectors):
        tape.append((7,b))
        for x,y in vectors:
            n = max(x.bit_length()-1, y.bit_length())
            tape.extend([(6,n), (n+1,x), (n+1,y + 2**n)])

    def band(L,U):
        vs = []
        for r in roots:
            t,_ = gauss(p,q, metric(r, T*T, 9*U*L*L))
            v = dehom(t)
            f,h,M,S = stats(v)
            if 2*(L*L*U*f*f + T*T*S) >= (M*L*h)**2:
                return
            vs.append(v)
        if z < 0:
            r,s,t = vs
            if dot(r,s)*dot(s,t)*dot(t,r) > 0:
                return
        return vs

    v = dehom(p)
    f,h,M,S = stats(v)
    b = next(i for i in range(64,-1,-1)
             if S*(2**(3*i) + weight*T*T) < (Z*M*M)**3)
    emit(b, [v])
    while b < 64:
        for i in range(64,b,-1):
            vs = band(2**b, 2**i)
            if vs:
                emit(i, vs)
                b = i
                break
        else:
            raise ValueError("band")

def leaf(a,b,c,d,tape):
    # Mirrors 'form', 'sieve'. If no tape, just for chunk cost.
    if (b*c-a*d) % 2:
        return 2
    A,B,C = b*b-a*c, (b*c-a*d)//2, c*c-b*d
    z = B*B-A*C
    Z = abs(z)
    cost = 4
    if Z<2 or 3*A*A > 4*Z or 27*a**4 > 256*Z or gcd(A,B,C) != 1:
        return cost

    def F(p):
        x,y = p
        return a*x**3 + 3*x*y*(b*x+c*y) + d*y**3

    def dot(p,q):
        (x,y),(u,v) = p,q
        return A*x*u + B*(x*v+y*u) + C*y*v

    aims = None
    for m in range(5,84):
        T = Z**m
        if T*T*Z > 2**167:
            break
        cost += 5
        if Z % 3:
            lines = [None] if any(F(v)%9 in (T%9, -T%9) for v in DIRS) else []
        else:
            lines = [v for v in DIRS if F(v)%9 == 0 and dot(v,v)%3]
        for r in lines:
            cost += 9 if T.bit_length() > 60 else 25
            if tape is not None:
                if aims is None:
                    aims = list(roots(a,b,c,d,z))
                solve(tape, z, aims, F, dot, m, T, r)
    return cost

def digit_info(pref):
    if not pref:
        return 3750000000, 25, lambda a: a
    if len(pref)==1:
        a, = pref
        return 150000000, (a or 14), lambda b: b-(a==0)
    if len(pref)==2:
        a,b = pref
        return 300000, (445 if a else 2*b), lambda c: 222-(b*b-a*c) if a else c
    a,b,c = pref
    bound = 37169 if a else min(37169, 204*b*b)
    A = b*b-a*c

    def digit(d):
        t = b*c-a*d
        if 2*b*A-a*t < 0:
            return -1
        return max(-1, 4*bound + t*t - 4*A*(c*c-b*d))

    return 1, 8*bound+1, digit

def scan(left, right, tape, pref=(), key=0):
    # Mirrors 'search'. Emit tape and yield cost events.
    if len(pref)==4:
        yield key, leaf(*pref,tape)
        return
    w,n,digit = digit_info(pref)

    def lower(k):
        x,y = -BIAS, BIAS-1
        while y-x > 1:
            m = (x+y)//2
            if digit(m) < k:
                x = m
            else:
                y = m
        return y

    yield key, 8
    i = lower(min(n, max(0,(left-key)//w)))-1
    j = lower(min(n, (right-key+w-1)//w))
    if tape is not None:
        tape.extend([(20,i+BIAS), (20,j+BIAS)])
    for x in range(i+1,j):
        yield from scan(left, right, tape, pref+(x,), key+w*digit(x))

def chunks():
    left = cost = 0
    for key,c in scan(0, TOP, None):
        if cost+c > 3000 and key > left:
            yield left,key
            left,cost = key,0
        cost += c
    yield left,TOP

def join(i,j,depth=0):
    if i+1 == j:
        return f"piece{i}"
    m = (i+j)//2
    sep = ("\n" + "  "*(depth+2)) if j-i > 4 else " "
    return "(Chunk.join" + sep + join(i,m,depth+1) + sep + join(m,j,depth+1) + ")"

def generate():
    for i,(left,right) in enumerate(chunks()):
        tape = []
        for _ in scan(left, right, tape):
            pass
        n = 1
        for b,x in reversed(tape):
            n = n*2**b + x
        print(f"private theorem piece{i} : Chunk {left} {right} :=\n"
              f"  certify {hex(n)} (by inline_nat_rfl)\n")
    print("public theorem exclusion : Exclusion :=")
    print("  Chunk.all\n  " + join(0,i+1))

generate()

-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Mordell

private theorem certify {l r : ℕ} (tape : ℕ) (h : Check.fast l r tape = 1) :
    Chunk l r := by
  rw [Check.fast_eq_q852] at h
  exact Check.sound_q852 ⟨tape, h.symm ▸ Nat.one_ne_zero⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem piece541_q852_oai : Chunk 23320124816 23327308040 :=
  certify 0x22b643a5b2df474f0f0c016de16b6c8d4a768e080a7762838e163e364745002276af79aa0efc7d82018029581290ce00c9c30292c9ce439295ffc567920091fe3cdd4a63797bf0070959a811633df3db592044171e778e31f6aaf4003954b655225e65e7e0642d8ecfd527029bb00e8d9dbe6e6e7ee895a3802f577537d84a071acb1c0dab8424471ed6802f35e9c12ae4f4f656ab34f6c01dfa2dc5e15a3b475f931316ca52b0c82f4f140261121f90e0428f55dda58ec81ffdbd060d5402edbfc4257cb7cf436e247e00a6c27e268b2b71b7f0fd53034ebd2d4d1859d69f89d739537745d645f49b3402a3865294a79dc59e081c4149e9050a4f9070072c0c8f76629b135ccb5e80453e70663a9ab4ec871c032b0df6f8bd56dab9efa8a6015b27dd70d4a76d3a8f96ca71ba052f11798e01e4deb7362db05d0f4004f96d1fa503954cba9e681ebdffcd7fe0ab95060283014180a0bc277e739d6f60f9d2298e02f93cebe5bc8cf2e408003980012800508000f53796399ba0431aedad9600a55cacf17c3e7ccc7c70083b25e3ccfe51809e18101b5510552643ea2f0c03da3066b948e0e51186018836a9327ee238b0f1406d5b7a09d8cc1dab46280637aade0dc8efae2cb1c043c1fe5c754aeb95b36480dd12b0b96172015ff0c01e18208dc3735019962810d33db63432a7b3230c01c1cce97c5016dbaf6280735e4dd59ac046e5cc5030b809f5d8d20691036380311ba47caac6bc0de0fd7a840bcf1e3be280ce03334548bd4dfc70c0986f4f74bfa0950778602799b723a8e910ae77140c77726aa16ceaef37e017bde73ad337c0fd4c3037b5fb890ac957811f0860f5a60f39fefc01c48e9ea9dcdd10f7e00b2736a159c9fcda58b24017ddb1d4f6b900ade819cc2d3fea47c0ef2c10109632314b52be2b7a00f24d17f96678105c7c70049d05bd5ea562eb7a016bf9cca8b575074ac724039d22d7d4c0999c5ee28065392b531339496ec0871dcebc5c5619326e2803192da965e8d41eec01afab6f5b6f59d95172a346c80b417a06e5c335eb8f4c714b4673f4f745d806d082bab373ffec00375b4c016ecba126fb856dc7af1ce9d60fa1c923005ccd00e1d0479cf02f423182009ab1524d22b90a3a2b02f540d77129c3fcf5c5a774867116075c0986518b2c04d3b196ba2116f0f58600d4d7ecf115aa214a5a08a3640dad1928960d47fd0b03c90d7563857fb1c0d38095866ea7371d7e01a048f3cb8e3ec487bb2402208a744ac62326de8065d1804c59e533f64eccd00e256b24ab09cd972401bd9e2d39638fe7b1c0e755bff6a159aa5c80ae1b5469ab0987347abcd02319cb0d6d08571f7a01ae14d1c4b3282286694cf006166aa0068dd76a57b6c4d0b01535c359b2c03f296df69d3f185d7e003d68584eea70af64d317440a770002b7d2e876de8f0722139e4fe3f85cfe7d3003cfc75fd3f159a9a088fd69964e77e2932403747a11c17231515e807dd4dc731ce50175fd0372d903b25a8a2da59fd97668c82b1f52e857d699f2c003d78422d4595658f794abd0e43ff714019da3b649b90ee9de801075b36d5455f0828972c03cc16560b60fb56dc9e90d306d64d7600d62b340395f82578d7f5d8a6123667a15221022c75cf03cbe197446356ff720189811faad2a9d27f337cf001d4e1f2b1365569c4002740006c0025c000552a8e14371183b3fe96cb00f6a342735e2c40abd79203de4944a8f4ba2771db2404ba4cc2cc2b6254edb39601513996b391a4fedc8724063127a329c53476b5a2480ef17ce4f1a16dc70de4903fd5ae65d84dbb1a8063819797163de2cc0f81871c0c603d207c5930bf8e18e04877a9dd25f6d15f304080049800358000b8000580006800048000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 23320124816) (instOfNatNat (nat_lit 23320124816))) (@OfNat.ofNat Nat (nat_lit 23327308040) (instOfNatNat (nat_lit 23327308040))) (@OfNat.ofNat Nat (nat_lit 1239573570289535894656047634502414703082717894069010729561888053674801378399724012476734717214169558546458007838649148274077711370728667305211146224492795880552439397050870157889340477444943797432961651328167431501414210028004053510747763473303498845504045627672272371332914876176087471769544138594626345709739515473474364181282774528773797796193733059105238882948662715406506273092823973884425433644444151607710504911096380291591147249227300734704233122719699325127640805850475979967961458391161587156330598495718778008189284296787711356207847958713924131563790300958592821631672041770470149873056743404877253636765255812042355070135529509288170316487880807926254854066173986298845857944958220392789530055839592531063350949859095104592579685311455109714256594547475133115790097399240198166419409001160656230702505400621971836547579836343365437198876778714974390840018125679753122249926692981154752834462860126194844677176598354561954899074027044272200508300594471599362428418336603025329970953790458613049752851440108611255820604540906674406615762841442736074523772274512925776895183507450727166208337188399136714706102381887786311716540477421414319342200690386112869225694363528005231082119556729390771684210368510366030898591795359581665460514349219130316717485481042414976003848951514721167350758945017393627347382630945515550368285794379194670090222778965286261326238273307405213393223546992239124339518009557315437234569480067273947836087009620807415373483039452624901029047058665974982663047580375952442729572613778745370193056130950537681386796313450302784676196664045590759355182736901479449979862706132308818685545868886973380283971149167830821519704757286154890985442613093810643525366936578349133408427050012516449014690655506853550598590383520880507958732241792883509598936406171241750726951973862713821367532622372158140192859125372166638602055344769717118031606859546945383462167097663436409998527817342839219953189725035252589968317976008643265600303004782457364433738497300896563646614218738958540280115475233195275499301191145366463694233293055832956538355477311452709167368228882100746550482041638218489587593198038641672674658237617773357022409315164177376916309348183318938853075816249929870840008044760076149189043908788753707001816870329731174013236893718943016758319598476676135713123860049736273303952636418604216832792515422239153327452571892276282756465946308159065206199250568009968716861922568008261175645854255162692313008555769339751049780739314825665678326802385965936966296090932512678316087057814953147398522602846186098686875959364929765799380486663141176522619074888487681969206072247686859888503020668148043217314150759989910048537985838018152734026012106359737672921771484880282872946770334320305561624983332082808616671589546682998471854909850011060223694962108333794620755123553614434377414673768782550452239669049996226155607514534472533478185973831228523615989081283156781502775296268992680690007964828630490942570509497736368391248572470785870183777299847799831325905793017866891458280794024276038343695970506577310003795400909770583962971355400800594067214059778748700632242101964948336921099106668655160793704737160633957358937185741401577343396420409905470584931310359576214514395328231545193027710174923157021392901) (instOfNatNat (nat_lit 1239573570289535894656047634502414703082717894069010729561888053674801378399724012476734717214169558546458007838649148274077711370728667305211146224492795880552439397050870157889340477444943797432961651328167431501414210028004053510747763473303498845504045627672272371332914876176087471769544138594626345709739515473474364181282774528773797796193733059105238882948662715406506273092823973884425433644444151607710504911096380291591147249227300734704233122719699325127640805850475979967961458391161587156330598495718778008189284296787711356207847958713924131563790300958592821631672041770470149873056743404877253636765255812042355070135529509288170316487880807926254854066173986298845857944958220392789530055839592531063350949859095104592579685311455109714256594547475133115790097399240198166419409001160656230702505400621971836547579836343365437198876778714974390840018125679753122249926692981154752834462860126194844677176598354561954899074027044272200508300594471599362428418336603025329970953790458613049752851440108611255820604540906674406615762841442736074523772274512925776895183507450727166208337188399136714706102381887786311716540477421414319342200690386112869225694363528005231082119556729390771684210368510366030898591795359581665460514349219130316717485481042414976003848951514721167350758945017393627347382630945515550368285794379194670090222778965286261326238273307405213393223546992239124339518009557315437234569480067273947836087009620807415373483039452624901029047058665974982663047580375952442729572613778745370193056130950537681386796313450302784676196664045590759355182736901479449979862706132308818685545868886973380283971149167830821519704757286154890985442613093810643525366936578349133408427050012516449014690655506853550598590383520880507958732241792883509598936406171241750726951973862713821367532622372158140192859125372166638602055344769717118031606859546945383462167097663436409998527817342839219953189725035252589968317976008643265600303004782457364433738497300896563646614218738958540280115475233195275499301191145366463694233293055832956538355477311452709167368228882100746550482041638218489587593198038641672674658237617773357022409315164177376916309348183318938853075816249929870840008044760076149189043908788753707001816870329731174013236893718943016758319598476676135713123860049736273303952636418604216832792515422239153327452571892276282756465946308159065206199250568009968716861922568008261175645854255162692313008555769339751049780739314825665678326802385965936966296090932512678316087057814953147398522602846186098686875959364929765799380486663141176522619074888487681969206072247686859888503020668148043217314150759989910048537985838018152734026012106359737672921771484880282872946770334320305561624983332082808616671589546682998471854909850011060223694962108333794620755123553614434377414673768782550452239669049996226155607514534472533478185973831228523615989081283156781502775296268992680690007964828630490942570509497736368391248572470785870183777299847799831325905793017866891458280794024276038343695970506577310003795400909770583962971355400800594067214059778748700632242101964948336921099106668655160793704737160633957358937185741401577343396420409905470584931310359576214514395328231545193027710174923157021392901)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece541_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece541_q852_oai
