-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece654_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:47:53.75181+00:00
-- url     : https://prove2.me/submissions/1118012a-1e37-488b-b27a-8b3d2aafe6de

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
private theorem piece654_q852_oai : Chunk 35035384712 37509659216 :=
  certify 0xd10850d5b30053f15624b009195b64464e78fc1f8100057000470008b00053000930005f0009900068fffdcfffd300002fffff0008f0008d000890008700083000810007f0007d000790007700073000710006f0006d0006900066a0c0506028303248ffb57295af010689202e29afee36b2906104d240800388003024ceaefd7da8cd869f99600d8e4e6037d33c02f401b1c9cc06fa67805e8036393980df4cf00bd00f9cdc09658ae4b4d94a581000850005c88abd836efc1c99f5eb2c0421d7006fad467e90e8e07af4b8da9ab5ad662f47004987137686ffd7be28a07a06887abc20b16e8ac7037d82196660ec3ff4323805206cb2cba3142f47d49031de6042e6e92e9b1ee920283014180a0c038c327c28d9778a1b729603589316bd63eb2d146f240800458002b8f2274d1b64c460031796077f403218897bbb5cfb24014e03a84fd4f053fdd64801b514f17e8bee22cf45006638c8ffd6f508c5f804da186f353c91d21271c01de4f12666c329cf0e2810008f000505ac422da55e302c6ae54d00cba2d5cd0cc6400c4465805de39a56f4526b80351c02e97cbb1733e81db03e4806156835c50b2d355f4503580ba99cfb510f3e08a0159205f2302e57209430048be5055e4d31a69f804355eabcc015ba2db4500d71707b50cb9012b959201d81ee66bf08788fc54700758192661dacfaf0820283000a90e3d335fed955d8a04002440013595baec653d3f491097240581e1cbe5dcb685a60a480b0f7a43b3c3b88250492c0415c0bfb445d97f7608093625e720c295b858672c01182d5740b8b070cf62802f422f53e8b74f291b1c021abaca3f95ef35208603817dd11b022874030408004780023d546998dcd18c84a59a4809515160aa64535d8fc04d0157a2ec24e8a7164228a01371c6b5d9b0ea9e9c3018ae1b83a62a207a7ea38103459b2bda94a5cbd00fce8a81d4a8ba9887a3803d5594237671d94d410054ef47c57dc22899f805e3348d5a48f2a67851c006b18668dfd896d8a0806f9c3df1f1dd938870c0d5a16ea2db2689a80afdfcc0fd8ba26af41000cddca062117d8a2820283014180a0c06d51c130e1199f4ca0810008f00040b8101a05542efe474f1c06e425223112131f0662800560711af2ffdb06fc503906cbf4596722a8ea8a06a35456416dc34414c300a21d9cdabba6d960e180dac80bff5eb36400fc0041a35f9b6aa2def2b3a6803dccbf8d95a43663d020011a0007a7abc8e94b5f63716b69200384af4077e9a85fd430167f361ef9a864f08a18044befd01d8ef39801d92c005988b82ba613abc968e00b2637fec24e66c6dc30370130940a4889468a8a003ebd23b3c24f98a5b4700f78057a9d6260bca8a3805d06d02290ecf933c100fb7b2d4eb7cc2c3dc8a01d93b07c55cc4cbabf140579b18139b3e77167e06283c35c03fd345c8c300ca9e512cb050dcc9f81a8f62f4f0b2391645b52c06bd489daad58e05778248035fe7d7f4a0360c3d03fc5ee650830b359d8037aa76a2c7346fb9014180a0c05060283014180a0c0366ea920c496738ada99603b0caaf8671c9b302001120006c7e16457069e6ebede5920167e57fef1b78db6a1c700ddf6f28047cf434f623810ded78467e455d74f4500e0144a9111f63f25563801c113227ed5ee702fc08004280029800208000d80009800078000b80008 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 35035384712) (instOfNatNat (nat_lit 35035384712))) (@OfNat.ofNat Nat (nat_lit 37509659216) (instOfNatNat (nat_lit 37509659216))) (@OfNat.ofNat Nat (nat_lit 8385552240689652874423512417380833745693964113826050262397651629048120131021562567468118189584826583030639227468150848447539239095619766350318643845159414951799525649004295145134596561353596194112898098091109172520461530669357458435884876207411157714941505914937017816377097363126894918817553519570716524233205579178408273717949918140839032519329119564914926862050340468430485989332437220513635897710499380739304009632359354655693619105880969960933488169743469791983585127248795169763002130011029605817423634519887783666660973222560985933436904757045067009688313864091418640399507031292706982972190485708458401860980758778265498437959100156677752189786263279737249430593286064708009060827380485578007970749476186447441110061781199156359051888504551019579102588641183682720551683007413169207495268661299434284498300289277217544968528579938588219664136135278628173692276606816372413004428744510838686373706304822246534523801339743483652306992719206409826725783107811530520713899756880769674725406781250464952734260971868331638806457819416416913684568668961830917586828822298786744615760413951709564096927338907325743805837403615704592276689823899449321865711181758259554108385861633207989382202011026676225018022199628475309630811982096435481741865756466446346897482577725123162923758317570351085164586031121186221008101538673321341661568880324150170456348542538726528217594078857305912658129463681435274992687445228989027798763008279681584437417198078822902507707349280617339848098713888204915855503641371963094283009474658721521298241322614791688500898564392505229142783439797343203266214229945111666370497975005044679636944776104307126081371116655795535459771383124259563435129766904284264499243151361994556977111778796543712870631271194423034807081471458333010325835163568858089731079796624898303828735056592994176565410929833501032611873954056726152031263179277591058807845970521092999778500399000544863314692672230301939924393499311962754941677585437598366765151163693915573842042799496874184211646708706645388917085307756570520999794219136078898436074018085160738298784679895794128171989011696070530705778482087674315059724437340686655602717666883896688439275191445743758671030022426883904437282272843340153476681928967664544576194665687161800965783134760387942885763509597986245648457623703729356260566290537117469595471969333423403076134409527771014768285015049517801620409774291707450380815298092153148866009758758297421467817588492183311916171636163799041786378397659456869943300075344618618445832060527967166370281970414588274768502959102138644745195553619090131483771596174641614536780146436409943323272496168513253148345974529508060001511773369587957717377774634693306791857748967804052836225460532164945217200486097681754023816626474494400928735216321530313519745532364045970017764350711542527275348956851869724523142524676978796098403888503162042340269910543882307348661543717016563071816240550538665681690820616) (instOfNatNat (nat_lit 8385552240689652874423512417380833745693964113826050262397651629048120131021562567468118189584826583030639227468150848447539239095619766350318643845159414951799525649004295145134596561353596194112898098091109172520461530669357458435884876207411157714941505914937017816377097363126894918817553519570716524233205579178408273717949918140839032519329119564914926862050340468430485989332437220513635897710499380739304009632359354655693619105880969960933488169743469791983585127248795169763002130011029605817423634519887783666660973222560985933436904757045067009688313864091418640399507031292706982972190485708458401860980758778265498437959100156677752189786263279737249430593286064708009060827380485578007970749476186447441110061781199156359051888504551019579102588641183682720551683007413169207495268661299434284498300289277217544968528579938588219664136135278628173692276606816372413004428744510838686373706304822246534523801339743483652306992719206409826725783107811530520713899756880769674725406781250464952734260971868331638806457819416416913684568668961830917586828822298786744615760413951709564096927338907325743805837403615704592276689823899449321865711181758259554108385861633207989382202011026676225018022199628475309630811982096435481741865756466446346897482577725123162923758317570351085164586031121186221008101538673321341661568880324150170456348542538726528217594078857305912658129463681435274992687445228989027798763008279681584437417198078822902507707349280617339848098713888204915855503641371963094283009474658721521298241322614791688500898564392505229142783439797343203266214229945111666370497975005044679636944776104307126081371116655795535459771383124259563435129766904284264499243151361994556977111778796543712870631271194423034807081471458333010325835163568858089731079796624898303828735056592994176565410929833501032611873954056726152031263179277591058807845970521092999778500399000544863314692672230301939924393499311962754941677585437598366765151163693915573842042799496874184211646708706645388917085307756570520999794219136078898436074018085160738298784679895794128171989011696070530705778482087674315059724437340686655602717666883896688439275191445743758671030022426883904437282272843340153476681928967664544576194665687161800965783134760387942885763509597986245648457623703729356260566290537117469595471969333423403076134409527771014768285015049517801620409774291707450380815298092153148866009758758297421467817588492183311916171636163799041786378397659456869943300075344618618445832060527967166370281970414588274768502959102138644745195553619090131483771596174641614536780146436409943323272496168513253148345974529508060001511773369587957717377774634693306791857748967804052836225460532164945217200486097681754023816626474494400928735216321530313519745532364045970017764350711542527275348956851869724523142524676978796098403888503162042340269910543882307348661543717016563071816240550538665681690820616)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece654_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece654_q852_oai
