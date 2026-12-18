-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece121_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T02:59:21.80559+00:00
-- url     : https://prove2.me/submissions/d9240ddb-51e8-4cfa-a48b-6250bba92673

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
private theorem piece121_q852_oai : Chunk 3805957416 3806274312 :=
  certify 0x34e689ae1cf871dd501b4d03568957396b540d9d81141565645e0770790494d024a618a1776a3e3d9f814fc01d359b6d1c9ab149023800d33549e3b7158204c7cadcde2170872bf02877a9726f4fc4334af920488e78c838b1b50d14301c169d9fdcfdcdc419bdc6aa04e1fc231a5d81304f3e9e2515c38ad6a4d5bce228819101c3fef53f34a8c101af61c89c6c7bc6759e168eb814f260e5b9e19fa38f645e621e69e204bb8f00a781a2c2bcad82d59fd3d01cb45f58eb39c4bdcf36ea980e082cfb7d5b130f262bf548a7d288bf73669a04e1506e4b39f46a8f43026fef6e353a6d6eec1344caba186734e3795926a7f514dec6e9f064361e6a5241956a8816048757f17351b4ea82c18e10bf6381e39c29a2050baff5b48a48713b02504a77195fb0b369adbe0db29aafcd9d8aec6eb09dfd47ed6f63162e3ef880fe279f7ea8142ebfd6d22921c4ebca1070ee65538227760122c8231ff52533025fa564f6e3f0e41c0a381ccd5fae02cd3d350b0c09f73244e9ab9a8db7e0576fdd37ef28b3aadd4702ae496f5d7804ea464292056aae7e57d1b4c0abf01b089480fb7a5c824b29205047cd51b22a0f84f40997d523531800734485f9e04ee875dfbc67b34970409bfca362db6d984693ba68169d812aff0140da790c0709f4d9159c55455e819b5534ffce4934dc0991f8aa118f25e187a8e045b32113c9d2449baf140abb40fa4771dc5215860539da0649d4c719b2d47035932a15bf67caf45a8a04791ba228e3e8ac154c701480401fc676f3e8e58a0512d11810f234831aa52407e7d74dff227d5f226280f528c959f5b2957f41024cc4599ffa0ef0cdb8a0689c44255eb3ef48d04067bb73d9cfbfc870a0812561e51019565ab3c5c902e57ce6ff5e7f39f361920518bdecd3edd97f3c9d240cc315bdbb906a446a08123ec1e1fe5f84e62c8f2c0aba366ded743c78ef6d96044069843f3d58782edf4b02b783dcb75a87329070a58160eec54ebe5e06a55d4902d34e088673553d67ae381a4d1eb0c79a9c95c534902c53ec82f35d88ff94292035cb8b7063c85597c0fcb02102e409b3b589cee5ba5812167823ad66339b506f4d02ba6eb6c96d9ba61d50658145dae332ca42ca046f5cd02e07c64e31e9169d735a5813b0a0ce502c1b084f88cd0322491ff8e73a5597b2920459cd23215fca4222ad53408a7e091db775c9a9f3526814f91dd5ecc7676f13e52c0bb93191d670da012ea6960218b8e37bcfc8f4b02c7020e939d4b7c7e50b2ca69a039bf37fe52dd647438a73408e218a915763f4962db6681003790012f2d66a27fa97eb390a4ff3c0908d51fb29810f9b2fbe9e0444a96726c7c448ebbc7019497aa48dc1e410cbb9204838a2e11f30b20ade7240741a6fa4b320232b662812a675ecfcfe28bf4b0c0ced92e9a8dbf7321e8136e987195b72310f0f5b3c09c0a211f71175de1cab6680ec11089827b6be064c5038e931d005dabcf360a381400d591495d18b03831c080244801b97ffde7ffdb800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3805957416) (instOfNatNat (nat_lit 3805957416))) (@OfNat.ofNat Nat (nat_lit 3806274312) (instOfNatNat (nat_lit 3806274312))) (@OfNat.ofNat Nat (nat_lit 3830910024486745817408224098985623431325214300389649572566969918106061344211889284681167970641441883379773196777217438115165714109278312339480145192797987772962086372383702459182810254965166154943305969308450082825201033434241988794813115234047813601558937007444369697665911569690274577017687060447659101982165286612592753873764365221853007589850986530307124725096480182106422045292305925119832651652329441544150213749187986717583929977619341319592305721073780010467296134929899202852688752455055178164205270358323538783669764276945167945063218958355927462561731401969579755688731416599437671253234243985171454437607592573738111998364365494023350564118362733722031583603535732000837577804161850699349771254534501364676675625114715828592074523902950325547240029703350156227883331473540279600699920458007400727105502617066988407123634965388148902554803277327132794738818829767852544681784658070975048869244863139750042460139028704510089225746712783237282033031036094377990133188377735714308782615419351659938141360983370234771761970277964629198158317238971213233855611775295433006259215674031385031693017144867951289005267229663348042327444332969184385254559409664945855010183408835535977212191949326255557186818381101124679513415342133282541539964558901123026531898604532391738499889380476754402082440636221299867494172466519632718935504577749628130349257624087908870815881766055274367703092673580018041845448661326371654224738121122188149302309038583706063230014678742032623722218517987254375222557126171458771855196941901501215420160061403823332515690978942081789380182688283926661681059308380068092593259359307587406300345813580275032722634494324000981388615338536478477982912064406551361279320978261707830696351316837342703558964874256242138841823785575770800625065235549058108656499910338450329312412304052109949761169515147888823071042358472192152537523104966934288462185158882048251729722982487449546890663649942620697814705865457540582682767427468620542819790651592302421291293072211176157588608586717188596344581413602975832577158829969146354196380001828730507271887968674784440047716485907582709859196393922718936181341279132935888119088303622711181528137408676665944910459521813855061658809048194648793795954710863919555168323759080139246843738397873217920187890870115374258780249560417349914441250951141544583111564778651346833095652925148882548789703509594815696571636266703128672788919745948812254854379681380370880001297822044952410675468779245891391882792598618250645973870966108710802477066888525023367784057938447584453952492240904914766337311266477038345784620994133333133447559349518425820629201692226912830621005280109046970974208) (instOfNatNat (nat_lit 3830910024486745817408224098985623431325214300389649572566969918106061344211889284681167970641441883379773196777217438115165714109278312339480145192797987772962086372383702459182810254965166154943305969308450082825201033434241988794813115234047813601558937007444369697665911569690274577017687060447659101982165286612592753873764365221853007589850986530307124725096480182106422045292305925119832651652329441544150213749187986717583929977619341319592305721073780010467296134929899202852688752455055178164205270358323538783669764276945167945063218958355927462561731401969579755688731416599437671253234243985171454437607592573738111998364365494023350564118362733722031583603535732000837577804161850699349771254534501364676675625114715828592074523902950325547240029703350156227883331473540279600699920458007400727105502617066988407123634965388148902554803277327132794738818829767852544681784658070975048869244863139750042460139028704510089225746712783237282033031036094377990133188377735714308782615419351659938141360983370234771761970277964629198158317238971213233855611775295433006259215674031385031693017144867951289005267229663348042327444332969184385254559409664945855010183408835535977212191949326255557186818381101124679513415342133282541539964558901123026531898604532391738499889380476754402082440636221299867494172466519632718935504577749628130349257624087908870815881766055274367703092673580018041845448661326371654224738121122188149302309038583706063230014678742032623722218517987254375222557126171458771855196941901501215420160061403823332515690978942081789380182688283926661681059308380068092593259359307587406300345813580275032722634494324000981388615338536478477982912064406551361279320978261707830696351316837342703558964874256242138841823785575770800625065235549058108656499910338450329312412304052109949761169515147888823071042358472192152537523104966934288462185158882048251729722982487449546890663649942620697814705865457540582682767427468620542819790651592302421291293072211176157588608586717188596344581413602975832577158829969146354196380001828730507271887968674784440047716485907582709859196393922718936181341279132935888119088303622711181528137408676665944910459521813855061658809048194648793795954710863919555168323759080139246843738397873217920187890870115374258780249560417349914441250951141544583111564778651346833095652925148882548789703509594815696571636266703128672788919745948812254854379681380370880001297822044952410675468779245891391882792598618250645973870966108710802477066888525023367784057938447584453952492240904914766337311266477038345784620994133333133447559349518425820629201692226912830621005280109046970974208)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece121_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece121_q852_oai
