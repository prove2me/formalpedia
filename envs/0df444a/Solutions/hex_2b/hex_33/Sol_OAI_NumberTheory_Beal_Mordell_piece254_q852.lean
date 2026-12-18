-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece254_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:33:43.79013+00:00
-- url     : https://prove2.me/submissions/d3f4144f-bd55-4a06-aeaa-40a9d4d57075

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
private theorem piece254_q852_oai : Chunk 7573377280 7574015400 :=
  certify 0x1681db8ef84505a9c815efa0709ab6496370c500acc71a7166f4f3c621815d3529899e349d80c10256f079837e07320e58a04285c01c60c79348d04034ef77d9d17e86dc80f4043152404cf09070c0c9d097fcf0178b2dd86013198455b5971545bf01c0dfbbc790c2e315f818f30a687134e1b98fc08776707e5e0840d8e0819fb92869e9232b50115a769878c3cbcb782052c3e94babb7e108f40978d4ce4ae7319c97e01c75681511fb10edbf0233f6e4da36d4a6a033f578033b9cec07d935340b744e17982b5f9a5e804add902b3d26dbd674b2c071b0bc3cc2441b47e0808e4e5ce34824184cfc08f74992b71ff7219e807d8fbe94fcacb0b900d6ee825c19fa1f47a0018d3ddf8dcbe1766f92403566fc4796fd84d5e8024205eef1805cd1f75c90094c53d39c0c1a507a06cf95daf1ba56c04f40e618384822af79d7602245d0fa309c66d40cbc07a086314800d406150adf236b0c51c09c85a9bd11a947a5e81a47ddff5ca40ec604c50145795b697c2025dd8132666dcca3b31db90293e2309a1ec01b72030efcb3518ee533bb02e296235d5379585d80aa95696e950f030d9b1c033fb354ce0ecf8dc81000e6ffffec7f62eb44e1d4d9d8634d0214e0c6ddf9834c1d609203c7f07d48fac8dc8f0b934086e058e4c780302e568a6805ecf08be5589b62a93b2c082619c7a694883982ace68083a2dc598dee01414152c048346faabf0e80aa1be9603d1776d36e09e1be90407ad9692b8ffd6efacda480ec870d20af588307fb12c06675520763367952fa79603ca7a5b037c5908ce974b022d327e12fe7a4400ce2580b9d05d1e4d21077a3f92c091498c745b532e4b6a19601c21ea8c7d06ab4250405c7b86ee1a52ed7152d9606aed756469f4121d6430199d36afec6669d6dc8a0371519043316da85d554b0212d0bd2a994acd49462580f28fff129c54ad02d492c044b1f46b6fcce11b02a4809a9bcd43ff3e1c563d490120ed1a39fc6ccae3a69204ced4c270f889ce83f924050098a47c6e94c0c3fe480d4a4636afd7469123d4901e5a796fa795590f78892040ac432f5bd6754f95140898d9987ad456cd584a4806fa732253055a4a3410252485fd232accd560492036dd69f0d2b137169972408f74234f7415d6c3856480eae21ca6f9893e7ea849026cdb272f9cbe5ce7a03acc91fba641a15acd124077ebac09bc3ea15205a4816071e85df131c82ca91c0dcfbdfe4fdb41444ca281100a59281881d9085f1c08b7945a49b583702b08e04d375e0acc4755a881470146cc8e51e0b46b4bde3816d1b24c5329df2fc1c5031e76eb82b717365c08a02a571e5eceb9c81c3f033d0c70da1498145bb8a058ca92d2f8aa59fd6d140a2cab2106b043a96c86052f0c00e58296db18d140d604d85f64eff81c08606bb163a60d6653b0fc3004b299a2a7ae88c8a820699a0f1c481ca2c44c301b9628e0e0a0e9e95f81f9b48a8eabc6ddbac103d88a1546cbf70ff882071b27558f962fecdd0403edc8d3bd75dd45808607328628b50774e3b90401e7bd1b1c414af6e0689555a65527a5da1040798b874b6e6e1ca9e80708962a99df7189a4100f55fc9eb05b5999c8207a6d4e7220d84769bf0137f42c8d664d0f3382072b87c97de2a8faf3f037aa2cb8d61244951f81b8d4b3b0e3b0f31efc0800ba800428000d8000a800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7573377280) (instOfNatNat (nat_lit 7573377280))) (@OfNat.ofNat Nat (nat_lit 7574015400) (instOfNatNat (nat_lit 7574015400))) (@OfNat.ofNat Nat (nat_lit 254144221611841997481270455573027104414789875548325779414556688841314808717031105637363370659714948375678394654217511621964110491121373503013630754208526633821010363264870938648088475550627319525669738694434325340294712286421609946907863984943754189201914929011724558059334238079346415095836264320486507686698193335844589001574849606457531184501866917068041601210610118561745792994372095691574240222961385846538965461579550409696109909529489435463808118312663722078027492559888676436015966915192729206658214214381640974814828483913671503578611016948780079406021517347776638009460782067805549839013741351239937619400137224228912493197157814167946441248362188772772008059259494288088154706825303818210881689743481285601310945543986764325932240593442265117675395146402803820798894995830106984757869295932410459560168978742702610435383740272098065710100436534302919616368888097402479612371732450714945546423136014397324771877875692952985420783019411368539101341841205567574348812592685163064597181957342524528113087793244205384013399116247366229906055181389435384663975844124734287891533367082680673682686254150533543424057956591294234409461265934979087953976721393395246331886997752137123196511165171009421792664826369721981892918020096917254120392946180296024380668792921871414553669003905914642442447122531661446878037542065408552023608950800400301747935346671078599102793484992228055598590904015244854869027598307111941610457316671629717759289385439551449770024826669583501284834129309207108617326630468512823063988351332605210121391317222201621176900994288675637009122094005236318144611531762591517339244268134941344100734405911104994891525882994918240788386324359138321187389366533120089714321648074593700072166837500700265607211679580031187826639764181668328236196284521468882413201369488528165106410937450645484602692823874158003107082246290106831140451977906384667173541677529604171016152522940937421664046236829834747991173859068082759839817018081239000712729849613433952588628098538100548250330003460414158646204978915595448144864486256321541160243137897695668602917569522041133163924686377740119779072069669631273528381154156505006793314507234743215378028159304539787847661834815696709518030195885739635507117162474698740758863168237643241383686359958147494516105220524415055481528739046175003980969611060380902211509966028450203070480823776911802714190567445847544487283614972147495586666202711020156039272803453282529571341764750255534353736160714700084054731755679945274420118315565386929716039286376689479244318737521277130941257457262962351064535835083457431483241602708763077001216959977002436580730064040142910658089255245849419058613808423712396832615001673016178015185438887612548029186919176562546969451918407655419758990960155731954311722147711993512233526361127510530094619802262022649678684614986517013289641575648965046791829365389635558508130291455421715933475350050425493018134952864813708449792006687714540340641793) (instOfNatNat (nat_lit 254144221611841997481270455573027104414789875548325779414556688841314808717031105637363370659714948375678394654217511621964110491121373503013630754208526633821010363264870938648088475550627319525669738694434325340294712286421609946907863984943754189201914929011724558059334238079346415095836264320486507686698193335844589001574849606457531184501866917068041601210610118561745792994372095691574240222961385846538965461579550409696109909529489435463808118312663722078027492559888676436015966915192729206658214214381640974814828483913671503578611016948780079406021517347776638009460782067805549839013741351239937619400137224228912493197157814167946441248362188772772008059259494288088154706825303818210881689743481285601310945543986764325932240593442265117675395146402803820798894995830106984757869295932410459560168978742702610435383740272098065710100436534302919616368888097402479612371732450714945546423136014397324771877875692952985420783019411368539101341841205567574348812592685163064597181957342524528113087793244205384013399116247366229906055181389435384663975844124734287891533367082680673682686254150533543424057956591294234409461265934979087953976721393395246331886997752137123196511165171009421792664826369721981892918020096917254120392946180296024380668792921871414553669003905914642442447122531661446878037542065408552023608950800400301747935346671078599102793484992228055598590904015244854869027598307111941610457316671629717759289385439551449770024826669583501284834129309207108617326630468512823063988351332605210121391317222201621176900994288675637009122094005236318144611531762591517339244268134941344100734405911104994891525882994918240788386324359138321187389366533120089714321648074593700072166837500700265607211679580031187826639764181668328236196284521468882413201369488528165106410937450645484602692823874158003107082246290106831140451977906384667173541677529604171016152522940937421664046236829834747991173859068082759839817018081239000712729849613433952588628098538100548250330003460414158646204978915595448144864486256321541160243137897695668602917569522041133163924686377740119779072069669631273528381154156505006793314507234743215378028159304539787847661834815696709518030195885739635507117162474698740758863168237643241383686359958147494516105220524415055481528739046175003980969611060380902211509966028450203070480823776911802714190567445847544487283614972147495586666202711020156039272803453282529571341764750255534353736160714700084054731755679945274420118315565386929716039286376689479244318737521277130941257457262962351064535835083457431483241602708763077001216959977002436580730064040142910658089255245849419058613808423712396832615001673016178015185438887612548029186919176562546969451918407655419758990960155731954311722147711993512233526361127510530094619802262022649678684614986517013289641575648965046791829365389635558508130291455421715933475350050425493018134952864813708449792006687714540340641793)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece254_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece254_q852_oai
