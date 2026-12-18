-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece341_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:37:02.987089+00:00
-- url     : https://prove2.me/submissions/715937bb-a653-4aa4-b106-977194a30b1e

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
private theorem piece341_q852_oai : Chunk 11468279240 11470054548 :=
  certify 0x5eb440b5af079eb95b492011f411069360dc10bf00d2fda1878dbf533c3aa45aa067ffd4a781a22b2e551e4bf95dc4b8e5998a01f4a02195922489bb0198ebab81dfbee961e1806e97cb85912d145da6897f5c0200b3cdfa45f0f5c7baf2332f7bc71f1c7cc500ff2973e84ae7f4e5f803db347c4c14db8d790c042351b6f1051665e8f6cd1f130536e35e430244e0bc9e6ae59891294536f03cea8a99140d022ddc43e41ea55e80743509f275eb9b2ec0e34bb58cb9055770ab9afc1fc532503ec703b6e4d46cdcd95d72028303c074231892f75978a0c00c100b64bff55daa8300f767ec10c1515b7f4646d07247cafba72402b20f3328763b209438e07bc8597dae1f0334f40136606174a52ea932d6b7bec81c707e7e400ab82dbb1ae759894adbec82162806d7539b9e0aab50e1a6dc2861df448b38e07bd1034d7a2a94d08c6d3d99d2eb6fbe58044c5a0dbaf2d9e39b0c0a33e6bf71c48dbe5e807b86aed7c4b2e968c4c4b4d9023519b8ec1f51c82b82e508eab1a1a8a47cf023519b8ec1f51a8b3bde12a51d02b3bf0062038da3d494e920eca4d5e471ee40d241d949abc8e3dc80056e87265cb12b188d8cd009e93b36f41d015ba1c9972c4ac6236334027a4ecdbd06100039000072c2ca57ca607038d809cd023874e4cf4aa0a90471e581062d89e5fd2412c8f8b2c090cacf2d3fd26cba388e06d1a3cf1a4f15810d3b2406ee50feafb02b2d5938e03c2ec792eec320c9a3b240c899a2f0cd9a703076280674fef0e94a947cb0c50366f61e7893512967a008b9f24754b7f356bf0152fe346f7b512117a0561849366fd7fa6dbf00d27cfc75a117f7d2bbe58181c255fa3fccf18cfc0388bbe9fb07b9d68778e03b08c13b93bd09e3b0149f3ca43c187887378a01a90103e94c540505d0eaad703cdfe044716e177dd56a6e4664b1af48c1009f0eb5444dd7a03ef65a69b204c718eea5390042e3d22c1d125ef994820c819602d5cce3db7ba9bc83040d8160fc82a50495c81b02c1f9054a092b900feadbfffa1ea373bd0a6781bf18098271dace70eab7ae159ee5e6278a015f0dc4f5e516fc35a9240c6e45a2026a4d86f883bb63ba2c7e5c4b472c0d46fd405ad45fc8aa0801097b88cba4dfbdd92621996c008f7d67c0fcffda7e562ea63450fa5dc2231c0c5d72ebafe9d66a1b8b49173f323e7c8a54d033d1b0bf9c3ad40fee8a0086ce8c572dc020cb8bc1d5703151f8149aa7f45b7248b88b82d6d37cdee3313c0d284723f8e975d8cd16e5cdce26b3e5077240c67d38324e7e12db586004273a9dca587cb9da373440da4c9080328755a706cd087eada787240d35f3c0d666d235981f5d8983a256a682307aef4303310693eb4121dbea74bb518f3012fe3340387b1f63a23f8faab38e0390d2fc2b1d69262f4034c92f5d0f46ca3e4535fa601f37ff3b4d862cd3b0d45938e1a52db803c2a6813f9c37499cf36cb529fc674f8c3e1eb02e0e6806d80ab90e0caaf15590146d93419909ae480f356b1cd9e9ab23bd9ec490a855b920818b9d2f767a61689244fe6926155ef0145ae017a39a50e930f7b6e48db2af31040042400014c781a448b053f9d547cb00c2a5abb6953a23fc11a58144a95b55dd4429e7cbb2c070633414986c5ae0438e069ae1fdff1e69c7f4c30019c1a33b7d37bfbdae381fa9005db525914567c5025844ccd7f84c3e73116581e700bfe57b3e852ec02625bd57762a4253388e02a167763b6086f32f4061873e523a6b5104db8e0302f7053b2d565671c300a7d55e5115f15601e180e9512a6d62df3169bc5007a301f186df2186f8200eda312ee32b2ef84c3015c94ca92cb2aa3ea61807cf59cf2c1dee394fc0800838003b800058000180002800008000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11468279240) (instOfNatNat (nat_lit 11468279240))) (@OfNat.ofNat Nat (nat_lit 11470054548) (instOfNatNat (nat_lit 11470054548))) (@OfNat.ofNat Nat (nat_lit 13852298311818149620257057951591439068319985667567139413928021324564834179005711425358010259108977128673460634997258930324453971242659200198610559857339325861900987078515751330422802269025086618950078828318339072668489282081863836509237705147674586687579067024130586286359425221722310098635291257888140479601059788278838939055629826353618009520808077452254219932050241818586692799287435599251227123790207655647360655824005583236146527846879231325947813049296740427650016236551046916933181379226847194624552505626234600654322145281166219514390834305858461607295956534686257146932356230939753121428381610824435006068074715623313392270114809154017386847535847397887823566417077294099824796676082496724784555038909138439509988477581773396286279011562628395697800885262528601556377132482625887688381401518154935486198092358454576127046696232880437915377037867436997429480114083587610834784561087024504879247582817704752809282668204928163678061009976115691282056618883560881035155256832520397690366349133062438049198861473135043396139934811199450429013045360108894260084140083099319430782114782552990712292522929150012957489484547490510241169612728937046061286801888333960502823494368216009758668506187620968392163091602011690929876059118383083178938081854271454648457722962193485923871474223871784373181836556822808911952983629562179792748713929154987471687127960920392278682832782203537638150492714418653702828895990972058346882637281106204301646217048584907057137594384004401228902176843242975220312643595395620832851024295715232774610657395162910778360535211906550785582964733061716044614292928360572079436635914826155960886719436999285450696358673520274632175354404264151558440525412628598465249485456803542452451086510527335372243737544077894691391416062064694230506601363833953101651293589954257609055951620031431381734936836955526783120957339542787276594246033599152762544792657030052667517260711235001744812678673476206952177832577831332364082865589582034208322867420457565282653692525405714894753201804410069634117622902140923514473218570960734295727767593246796525634406519480629174100150215388388664391517425416529927898631607568171063360091043682483778160373050795306553985100852780114959107099808553531426162623577824149179344900633780129693486937083284140037712259314148943229320693285470084682580920986359615451569974520909803657687252489678617764918036814040722696181991518157556772446840256899529256806469211745937312405916419071823808973921841131671736577263063901776002933679126120934669275491140819505784808000989386319371537072431766273483940653744022776614039295835065415120756814223603449726855328979302198428486781193989277182580729046229516565252354521722274405534701812346770714131438697188392300472484215442153880281589203677787335139892983830912728573478654184377817407578052486969381740789004878624455340030759894995290641715277285963620161454055873344227107910932399446448060542611634413010890050229013912517113315915876856523805132686395471398749643298889939189487467059756585783490196854576699749867990912171205949479106215255032039369140845976498680717686913558506254809884193581302094120665160441489017332542115038825845830633959972072719653937656085542154561803262715349534141053654542170710245838594810519065852542241779668589780402178) (instOfNatNat (nat_lit 13852298311818149620257057951591439068319985667567139413928021324564834179005711425358010259108977128673460634997258930324453971242659200198610559857339325861900987078515751330422802269025086618950078828318339072668489282081863836509237705147674586687579067024130586286359425221722310098635291257888140479601059788278838939055629826353618009520808077452254219932050241818586692799287435599251227123790207655647360655824005583236146527846879231325947813049296740427650016236551046916933181379226847194624552505626234600654322145281166219514390834305858461607295956534686257146932356230939753121428381610824435006068074715623313392270114809154017386847535847397887823566417077294099824796676082496724784555038909138439509988477581773396286279011562628395697800885262528601556377132482625887688381401518154935486198092358454576127046696232880437915377037867436997429480114083587610834784561087024504879247582817704752809282668204928163678061009976115691282056618883560881035155256832520397690366349133062438049198861473135043396139934811199450429013045360108894260084140083099319430782114782552990712292522929150012957489484547490510241169612728937046061286801888333960502823494368216009758668506187620968392163091602011690929876059118383083178938081854271454648457722962193485923871474223871784373181836556822808911952983629562179792748713929154987471687127960920392278682832782203537638150492714418653702828895990972058346882637281106204301646217048584907057137594384004401228902176843242975220312643595395620832851024295715232774610657395162910778360535211906550785582964733061716044614292928360572079436635914826155960886719436999285450696358673520274632175354404264151558440525412628598465249485456803542452451086510527335372243737544077894691391416062064694230506601363833953101651293589954257609055951620031431381734936836955526783120957339542787276594246033599152762544792657030052667517260711235001744812678673476206952177832577831332364082865589582034208322867420457565282653692525405714894753201804410069634117622902140923514473218570960734295727767593246796525634406519480629174100150215388388664391517425416529927898631607568171063360091043682483778160373050795306553985100852780114959107099808553531426162623577824149179344900633780129693486937083284140037712259314148943229320693285470084682580920986359615451569974520909803657687252489678617764918036814040722696181991518157556772446840256899529256806469211745937312405916419071823808973921841131671736577263063901776002933679126120934669275491140819505784808000989386319371537072431766273483940653744022776614039295835065415120756814223603449726855328979302198428486781193989277182580729046229516565252354521722274405534701812346770714131438697188392300472484215442153880281589203677787335139892983830912728573478654184377817407578052486969381740789004878624455340030759894995290641715277285963620161454055873344227107910932399446448060542611634413010890050229013912517113315915876856523805132686395471398749643298889939189487467059756585783490196854576699749867990912171205949479106215255032039369140845976498680717686913558506254809884193581302094120665160441489017332542115038825845830633959972072719653937656085542154561803262715349534141053654542170710245838594810519065852542241779668589780402178)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece341_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece341_q852_oai
