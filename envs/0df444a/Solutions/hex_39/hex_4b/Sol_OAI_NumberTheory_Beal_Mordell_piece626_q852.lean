-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece626_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:46:58.161078+00:00
-- url     : https://prove2.me/submissions/3498a96b-45a6-4145-914e-84db8e1c1f1e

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
private theorem piece626_q852_oai : Chunk 33971856012 33988156484 :=
  certify 0x2cd199490e99d6fce66c901c54281536824ff9466380c46407f78963cf7cc1031c62fafe8078563b18a06ead7951a8b5c8e2243009c306dd505fca675f81a7005064597994f3d00cb5c381d1d985099f81195cd8e6ee23cb13d00eb94f6930cc9aa358204343c60d5416323dbf00203a3366371e434a81920185c0f5f01bab00d363a4dd5356b97a7ea581e17c3c22ef9afebf471c0e9569fd3639f70b56a2804df43dc3097ca6b903483ffdb26259066a863807f5221a24f48dad2fc080024800025ebfe20962f7e55408996061c00a2e237f6193b00c66587d208387e5f2e38067be676089f8a8c88c501118628f15650b6a007154e85bda9e5e9ff5f340a463066c7d6e484801e4805cf318a9309c89fbd00289e7c2f3fc66e5361805742ba8e71f02cc09838fb6033e59280d228032cdc9f627e2b473c3f560d901c8899ea6a9962db7e5742ba8e71f02cc0fb3c301b5da0625c806bc74759f9c11d0e6338afd9004c3d03e3f40a2bdd7f000590000445b27d5694bb348678c900a238d554ba1c12c9ad920182d79af91daedddbf0091fa53eca7bcb4cf5365808b7d046cd6537ab830c072b6ecfb39930cb496281ccaf6be0660e0377d4500f757280582b0922a38a012d4b2b70329baac3040253994431e291d4b7e01e118be3e1bbb795643012b08cd36f7123245f80e8a62001b8a898d6410011f452be35881eed1ce580ebc09f994ad8acb90377f2c83d76f6354bf56581050f11eb3cdae80bd0387da9d48a415f86418a053dd5be4a5478ab7004153ea864ca578938200d44e564da29acd965b4b6d7018ede8f5837c3775d7e54494d3bdcc0875a945036c13b50dd9a43db80431833524cd191d9227cd038165a619fbc64958b2e581c8234c68b4bfa06ad3c900200b1cb2ea43b78d82068b54c1ba1ed41110c303f3f80a3897982572017be67709e4c6b5996d3b1f640c1459b107cd9656de1462c1cb1511d137ecdb4b5402349c5a6796005a766fb9aecb1a4602ee0cc3ed5034c4de335abefd97700059000026ff7a6235e3ca5e58112c0da4cd2f23b6e25d5988e07d6db82a20d6cbb966c700c57ca0e3a48ce1a761805e2bbc2064b4666b70c0f720140a9041cddc58606f139bd830ecb6ae40e5c9b775ec1b18aaa33960163161d93d1c0ae3ecd24069b20d62117c9e7760185b2e31a9c14f9baac70090a07de2f54ef8a510f8d6b80149d87e6f4af8cbf2dd668ab60b06a0560803961e51bd18b3972dafc3d5038a004398ae6f869dc001640000fb94aa95c8fce1fc563240203b3201cffa2610e080dce828c44435049f6572c00389f5ff1ea36690b8603a4cfd310e7b5c53c4c7032f922947151869ade181536ecd8da02e839dc103cc8eca5c3cbb4e5d815bebbe0180d7cd89410384e5ee30d2bd06a10d65804f23a1987a42adb934b2c05c9b283506ba9535e80478247da7253b35033a004e4a80d3c1b81fbdce9e00ee3f1b901c230256b4f71e85182001a3cff7b9bd892eb151a076401ffd690f74355df8da6e2d30fb5ae825af13403495066d9b2156600f1c36409669195f6b5cb00c2f23a2b32ae0257a0400164000088cfd05b1f9c63beabc7028f15b67de0e3d867e8a014815432ab51eb63f040d509f8e4305dee4c638e03c509f585a90aadf27140486de1409de15de17e01ea7beb56d09245c31473401d35b95fa71ae4a9e814b5810f796dbb102000b200003c4f27efc31f2fed35d920089fa83e3ae78e41df14b03681e66318522346ba181bcd0726a30410e29dc5031f5f8e2dbf6a1c77a060abbe1a462599fd18b240f26a3c9167c53543b22816f10d458e608201430c0d40fd5f00b5f90a37e052a1a714307344104c3031aaa95724017519a82046445e8c3cdaddd39f140016bef9a1017f789858e06164a7f2169ad92296bcb037cb4025ce498d9818ef7a9ae2e0fbadc0d3546aab39545a5c80a29af8461c7e6beec0a869ac1b128cc96e06eb4b45ccb71f5ba8c3014181e30035a22adacf71ce7e4655052377546380b2ea2e6f588cf876fc08002c80009800098000180002800008000a80008 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 33971856012) (instOfNatNat (nat_lit 33971856012))) (@OfNat.ofNat Nat (nat_lit 33988156484) (instOfNatNat (nat_lit 33988156484))) (@OfNat.ofNat Nat (nat_lit 274390069412874804702217969996209066649715297792880998841789562403408902354854699928853794127210499664285379783035174701674596346356074493502540426383487754408843918409138481660326026163531417494297725420821138742437851799698586222847185350511379630198557401477310540878303561429213127720636457013946799851814867874807735006200207173927954354852098842286732574655700028993804803905843029648147879978690914376972080838297915326011478414308507755559536071851840807374646307312153517304564118622144715693570120782112192727091697210983898419854108146910527806317699448463396831665385656363918659734444076417087762285543540919285151707705507267942772154232015281422445720427595033666316015922594562787977881181684344272895179852636968615848537742023104165889078954164848300218470063566607372106391767610758840388999968091314504070744167986108295846121000271136924413489359822273456387517653722048213444960586561652359801263364179471234052327960889603604801493550366747083326558620034473316850021971165053428825976509392358954152933088016092334581214178386108619973922257922876066838608192145264994193470248533462427417163666279936006103841137366213536924877780375218715245252606016310728856970356799930155166597306237466552961371217586252345331143082805326527989722241009902568899423570837742837793920128385658956109259441859709594041406372200652050200077484213584855899598191612239844843235410074319776716748312242993476533068966291643282811298331485828602099202456892810575683336404638661466800827651233437740181285103714638019003365175829906840760815094736888877279769305798824225846946720925204754263510851146639468223349402601873932936672237769518047429895339287064258175407444637102351025672421140509258516929596050204386811778828861892151664115967973260176198077285891394280051458594627095541608658115160350540955168262008651717932799003381373924294924961059877626967212026725892297369361487508757745709018456088244398371272581204039969157908195691268154434986295179290556661079930730188547111581269382465623686950375252464151981627249663284216768462544940130135436167226480226512648068099815261483690435462239673602418515097949471508157249674488147379225337714843212227502289764940664005685451749746937110586356174007821654542716073773581865420327659460670087553509306319173493935929753014933677460109571251335794104331230667540468229132603697472251487685634947035198297858866453829098818302772138166657201202819663639478699639170134150723801505950243608347508758074554149844991131830352838020929343501124140279110423273538091783748056813032377826221857350084328198363110676439340907141287589682709674121548404273803324920756464307828961181557411903738490674285804992181165437100851270169077611559893373167413378922245761166073707218856829853790317143657578796446774416485059978140621915993791145470837285751869373667754332756758165358169493333017766118997791684979187427138276761483677382065543296403740126965185565634534415751304040019032285840652865506444722004225317584638585820848363504189966530290454294082711122579102148757630637543403536399715850285918877311505532103185248175560868241757914064564891602517214743201632492208058246443187920857701638825773934033904092565670367587541046966447074942727413597747272489113739817023281417443822026144811335746933256304788712379177605734748354889490463220453831451888297597906196397431082682225497078544931017765640788247142358310838062595036352643861933109779589927275749957068321226826024987766716842139990907050930989025896692884655985945322502697363371839176474527672761692500363977374715185110800528834568) (instOfNatNat (nat_lit 274390069412874804702217969996209066649715297792880998841789562403408902354854699928853794127210499664285379783035174701674596346356074493502540426383487754408843918409138481660326026163531417494297725420821138742437851799698586222847185350511379630198557401477310540878303561429213127720636457013946799851814867874807735006200207173927954354852098842286732574655700028993804803905843029648147879978690914376972080838297915326011478414308507755559536071851840807374646307312153517304564118622144715693570120782112192727091697210983898419854108146910527806317699448463396831665385656363918659734444076417087762285543540919285151707705507267942772154232015281422445720427595033666316015922594562787977881181684344272895179852636968615848537742023104165889078954164848300218470063566607372106391767610758840388999968091314504070744167986108295846121000271136924413489359822273456387517653722048213444960586561652359801263364179471234052327960889603604801493550366747083326558620034473316850021971165053428825976509392358954152933088016092334581214178386108619973922257922876066838608192145264994193470248533462427417163666279936006103841137366213536924877780375218715245252606016310728856970356799930155166597306237466552961371217586252345331143082805326527989722241009902568899423570837742837793920128385658956109259441859709594041406372200652050200077484213584855899598191612239844843235410074319776716748312242993476533068966291643282811298331485828602099202456892810575683336404638661466800827651233437740181285103714638019003365175829906840760815094736888877279769305798824225846946720925204754263510851146639468223349402601873932936672237769518047429895339287064258175407444637102351025672421140509258516929596050204386811778828861892151664115967973260176198077285891394280051458594627095541608658115160350540955168262008651717932799003381373924294924961059877626967212026725892297369361487508757745709018456088244398371272581204039969157908195691268154434986295179290556661079930730188547111581269382465623686950375252464151981627249663284216768462544940130135436167226480226512648068099815261483690435462239673602418515097949471508157249674488147379225337714843212227502289764940664005685451749746937110586356174007821654542716073773581865420327659460670087553509306319173493935929753014933677460109571251335794104331230667540468229132603697472251487685634947035198297858866453829098818302772138166657201202819663639478699639170134150723801505950243608347508758074554149844991131830352838020929343501124140279110423273538091783748056813032377826221857350084328198363110676439340907141287589682709674121548404273803324920756464307828961181557411903738490674285804992181165437100851270169077611559893373167413378922245761166073707218856829853790317143657578796446774416485059978140621915993791145470837285751869373667754332756758165358169493333017766118997791684979187427138276761483677382065543296403740126965185565634534415751304040019032285840652865506444722004225317584638585820848363504189966530290454294082711122579102148757630637543403536399715850285918877311505532103185248175560868241757914064564891602517214743201632492208058246443187920857701638825773934033904092565670367587541046966447074942727413597747272489113739817023281417443822026144811335746933256304788712379177605734748354889490463220453831451888297597906196397431082682225497078544931017765640788247142358310838062595036352643861933109779589927275749957068321226826024987766716842139990907050930989025896692884655985945322502697363371839176474527672761692500363977374715185110800528834568)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece626_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece626_q852_oai
