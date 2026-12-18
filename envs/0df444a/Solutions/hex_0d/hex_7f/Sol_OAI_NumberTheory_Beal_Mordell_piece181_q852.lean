-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece181_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:30:57.210997+00:00
-- url     : https://prove2.me/submissions/85a5f049-c38b-4481-a20b-65e58cf4351d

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
private theorem piece181_q852_oai : Chunk 3819541592 3819861576 :=
  certify 0x44b8526baa33f454b28a012c3acf11981617aa9140644d8419381959f186281adabdd80bc965569f51c07f74e02b1fba8433528e035b3ace7eb1b623793724065bd2c723eb3bd056a281135a890b1b615d493ec902314867574be4a181f80339949b0f53d8d4774502cbf1a529ba9dbf336181951c86eff7c217d7c103483d8208f398bd720295df5d09ec9f3b0c9140156592883d5a1780e081a7d26e130fee131efc09d5f184121c4925bf8602f3ebb79f36c30805c3011f35b95141ae30eb8200a67f8a9a87fad8755acb01a220380536479790beea7803527c3bc5b272beec03f135cdbe4426cb6ae6480d601a46ceeb813446264d023f625f744f4a7452296580f6636fe39f38a6d4c10251ceae6fffe6852333a581334ee0c354b4941afc061d38b1a16293bf751e480e7ddbc6f66526e70fc08360d78e061867135479600e78e4610e58f1ca7547022ba642d41c22d917a02942fce3ce20d4fe5d3240dad73330cba6e45c804d57b70c6b4bf343011c05b8664aadbca3937608e04acd56fbbb056ed403ec7ffb975aca383708e066ec9696aedbd6b7024db9eaf5e249bf1aca381cdcd2bfa7ecf8086fc07eaf8272cf38e13aa0807ae92fed01e6907d23c285501c70ee11b4f4df571fcb5982b43096f90f4c30229503c6ef8a7adb80a2c0f7ffe167cb7fb0c0cc30474a06848db04be480e11b7cb3d4d25c4a70c0198872ed97dc8056f75ff3ae05000117ea27696d3fda4a616d1aa1ca3bceb9606d771993778574157040203ce94af63d8c7ae6db8aec8101cf041389983adbd13a3d6b75e4862ce6e2811fb9120f708ea8eec07257089ff1111c51eba66816ad8fa8dc3d11996fc03227796ab7d80762ddae6fae004afcac30f41fb2f1f51c76a1e8b78e6b45e5810801a783b9bb3773c10060205f73164a97140b97faa01e88f63d9427b6d3a6993cf1a7d063bb782e48083f8f8730cb1324cfc029fba86993ae392b8e8676a8169e8a15ab762ecbb9ec7feedb89e91a8cb8e075f503a5d06a73b8f40c2c1faeb31b7ca4cce280d0291a67f95f8583d002baf8f3bfdc6b45d61811701df1607c959fbd008825e19fa69f11f82cf7a2039522bf09362ec3b737de3da5c2542920e8e078db6d8e8248198bb01bf9ada7c900c62981b92018c4f9db7783ffd0f401528f557e11fae3b6c2ae880ef311c1eac8ab8e2a2f8fde8e60f33de28068c8c1d38b3eb46ec090de1e53b92b67536a8e07a74c22c42f34bee400a1a212564a2f18b71b302a80e7d4faa0fc08b0e41116f5094e72f6f0a1812251c3b6fd4ecc63d0200529ffffe40cd80a98798c1b14919a03bb4bc69fbc499e3e73d4f017f3655d5bcde741d02920134d8e82a4d24f467ad2402a181ed911e28e8026281a9a1a0880789dbe49fc9022c331eb31a8f13b609a58116e3891b3fc902a6cdd2c07a1d698d9ba45b0ef68e02494822f27f927fc5f32408017e8012b8000b80008800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3819541592) (instOfNatNat (nat_lit 3819541592))) (@OfNat.ofNat Nat (nat_lit 3819861576) (instOfNatNat (nat_lit 3819861576))) (@OfNat.ofNat Nat (nat_lit 176037875009145718050626543529231615128980410028426418746691222893685433031127400314042017694272574765295752174783830815812581630020447298091797539512325012960907689700902631876265968926380939979271142871823623303758695017069791350989676467578903215370419837741733725593077881668417378704519315703335681695060601440398523564049662154048416379441365717535130425705739857175643409959264319929513139129907384729761121960808205818080568680142907056470009367268568804007989543571651847190225905869380739107791151375548116678262861799943679336851571645830556046340322086641408200764927959229022548232193234795802045892139307467599168452733551688287868087128289096148784144710251172428264416726421193424160619109626866529542865789336336256628494698011878328277775627018523749298273992142393528340160515664146553706299966131025605231565392840607822250497908265407857803767201229914770853592243261202924651857280497108341204445208302206919381612838931557098866076414313334432127040702969418009549328732306877039194351508177594468576360415592319019693461554289030024606565232618225874893363124776788013053995868515077177929670684911479976234312510992487414330646750433265096878896632058218141942696978774726759458047684398075698623542991931946716204109462769306513966461322671312978149522716956278698892076981856058445804991745463216797022957590769088902003136539742929619128660714960508812713282292935973620833457926234955320208467477437526073273998870299828367891837096796848240285799976037088534762399758598835342692048208824357626538345083563981660220540076792253197210079483309890762434532247562748974095980725527816856403706761104495904848884500853187813783564358299941878055498892463154681408660457852060974176496489496048573936943513395316980186536462724242143495863985518522212680912508645994081617649368072160100513353895077552531330910650990772041576987019578952220559421985684514463793773681422548980492939790748188892271594021235338536807540325562289829750407576698138758337035931516748675117643730771581633518036285276472886709250839867482055768532304834112130477499409131703942881570894579227327335551073618946779933418178141476869238984410963136233725282340571022829655749832740575562265650845149912886035763488433220941445480920066869828810447226395057982678602934508280460734321651837269909154310291304820418107223915443334800238532220075421179116670829038750563613588349358670165504273051490746792695790804286337323866218573489977355212480820963159298808903057297964898552161794489932378105562015421483114860051700882033969412673654252597195484848654650698611607207936) (instOfNatNat (nat_lit 176037875009145718050626543529231615128980410028426418746691222893685433031127400314042017694272574765295752174783830815812581630020447298091797539512325012960907689700902631876265968926380939979271142871823623303758695017069791350989676467578903215370419837741733725593077881668417378704519315703335681695060601440398523564049662154048416379441365717535130425705739857175643409959264319929513139129907384729761121960808205818080568680142907056470009367268568804007989543571651847190225905869380739107791151375548116678262861799943679336851571645830556046340322086641408200764927959229022548232193234795802045892139307467599168452733551688287868087128289096148784144710251172428264416726421193424160619109626866529542865789336336256628494698011878328277775627018523749298273992142393528340160515664146553706299966131025605231565392840607822250497908265407857803767201229914770853592243261202924651857280497108341204445208302206919381612838931557098866076414313334432127040702969418009549328732306877039194351508177594468576360415592319019693461554289030024606565232618225874893363124776788013053995868515077177929670684911479976234312510992487414330646750433265096878896632058218141942696978774726759458047684398075698623542991931946716204109462769306513966461322671312978149522716956278698892076981856058445804991745463216797022957590769088902003136539742929619128660714960508812713282292935973620833457926234955320208467477437526073273998870299828367891837096796848240285799976037088534762399758598835342692048208824357626538345083563981660220540076792253197210079483309890762434532247562748974095980725527816856403706761104495904848884500853187813783564358299941878055498892463154681408660457852060974176496489496048573936943513395316980186536462724242143495863985518522212680912508645994081617649368072160100513353895077552531330910650990772041576987019578952220559421985684514463793773681422548980492939790748188892271594021235338536807540325562289829750407576698138758337035931516748675117643730771581633518036285276472886709250839867482055768532304834112130477499409131703942881570894579227327335551073618946779933418178141476869238984410963136233725282340571022829655749832740575562265650845149912886035763488433220941445480920066869828810447226395057982678602934508280460734321651837269909154310291304820418107223915443334800238532220075421179116670829038750563613588349358670165504273051490746792695790804286337323866218573489977355212480820963159298808903057297964898552161794489932378105562015421483114860051700882033969412673654252597195484848654650698611607207936)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece181_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece181_q852_oai
