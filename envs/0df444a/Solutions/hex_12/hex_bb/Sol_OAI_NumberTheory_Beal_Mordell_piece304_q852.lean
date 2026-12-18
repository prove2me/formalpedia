-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece304_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:35:42.681171+00:00
-- url     : https://prove2.me/submissions/3a9d35d6-d3c6-4047-aed0-a85342b3efe3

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
private theorem piece304_q852_oai : Chunk 7724984640 7726193388 :=
  certify 0x157016c28a525503c1b266814f9d66782c277be71cc901e614ae923634d20feb39a06332f59aa434842b126cb025372f529148e70a8f599a052137bf06500afd6afacb00b8d9ef4d0f7e988b8201c970d056497358f3a2cb0247b275b92d7a9d639b6580bf1129ff340f197a4072c03b02bd8b799dd672e539601b5aa23662728776f40ea2cd8fe98ef0792b8603f6a54d31a31334db672405e042ac15808b83a60813df7a894287ad0de4ec90185010366ec6782ef8de5811edde3f8d446646b0232c0565a09f07ab8a0250c39606e14619fe99e4c91ba324031ec7ad24f73be657e0186b281b5512e5982ac700e79987cb9856d6dece381b3c6deed7fcc4eb6b0c06d06907d2d5ef72e198e01fe53f73a90eac7b931400c9e95b8a0267296058e02c339e6134d79747fbc7026ac659f3b5b9f4b1fe38024e4e8aac0ef1e8bd036c241716b8284588c638127bd2967a6fc374d9c5019ccaac43439df518f8a060f1ae510c1ebff6f4045b35e386eb8afe1078e0320241efb607996ea5c7008c47f880bc7c7e81e6380f4c6e2ffd25a3654ff1c06fc46fa1e82b5d23ff8e04201be93ba8424aa5cf24085a36bc8578f3e9276280723968a931acbca4b0c0338a07c4ee7a9098338e02ee9f06b5d4f81eb4c3036d19a4255fa5d6398201d05e9dfad74fd7fc31409e7fe459587b96cc36280d23d9e4db80806eedc50246c79170a04c883326381bfca195854acf8dbd002f3e868e7e76496ae180e6ff0a35792d777eb0c08709f845d1c9f0b5e81033dee339edcd0dc03fe67696c1864954fe2818630358da9978e1bbc500c818ba9a1f4c071b6181d23fc8729620056ac1030745138abcd1e3f16180f31d29756953b488b0c0ee0d4b70bb96e0e79860355851b9708e4a3abf03be3eab447078c5f182030e6892caf2fc3d4531406040b11355847915e080ca4e8baaa8cd460d4c501fd38a09d028de3cb820397548b55121a5b7018c80e0360d79e6f7a017e4f05b680a06d9bf027c14b1dad34e9a1f618156837b2976ca8e9230c0ce8e3e909c61370818604f710884abc06599b0401a69883f222ae8d1e0811440baba88942e5bd02c429881be451cffdf807491a89b1902a0c5f0c054eddc635628be0ce08153cca34bfc7132abd010f4c9dde8d6b98f7e18114cc60deb25c70afc1018aa86c5438692e57a02274a541add7057970407bc6a78e8b02f8fb7e0365bd15ed440702c5c302491ab7a924ec1a5d8096ded742eab5bdaec10363405b2cc7662a5d8190b5496ab74bf7b900f4a0d9386ccd855df80de672f82aef63fc2c102787fef545f83aad7a028300f2725964345d780e51689b9341f1b500d50d289a80d4947df81395f6fcaaf058696c101040dbbcb7a3a0855f80792e8f3c24c67256fc0c64d961901e9915160819f52e26536ac7edafc044cfb7d363ad26b6e0819713f37a77b4d89bd00a90099994324de4df80fa850d32c1a97830c100d7a8d5581483d8edf81cca63f08a586904bd0041d656c4c66e2f72040060c000bc0063c000a9999034caab1dff24a84b0175adfa10fee11e4bdf59a0310f70e67100f3d9e75cb0192424a81e13d780f2884081e63123d6c17cd0286c9279a9eabd0156ae58149ff0dcc254c6ce95472c0800c9800be800118000d80002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7724984640) (instOfNatNat (nat_lit 7724984640))) (@OfNat.ofNat Nat (nat_lit 7726193388) (instOfNatNat (nat_lit 7726193388))) (@OfNat.ofNat Nat (nat_lit 150639796593579412627940591821117376013264652102570014985142209269001062254833313190466205417478874085769643004467930496242769977295142820089126748993505832312355318676036124177568825203492091973911968232250550460946728236551150790893491498096988639062577324123437657495452299012062353909569566335710798145259921380822920896040484382881112371857576847925956184824453209459854091824619298808921776786582309216765719083791924766139053867002676499236985593711309261352484967292764437971467883705988421389399660668099754710020558917555543685618047841981765896262393657795203966059809794309859657219062820231603917418123091229935441108518529383158290714505189547978956723420607232620889387229035048832229981268230250634058700930641943618370822661980257276900039695820777687685021020668727854828689612387862623449843815831746352654975513000283838091298222055387058418213174636844966725874888208937016019080026749545135911261796888027490635169773644616705236230072655273527051174812891011018641113075477626641496400323365276337267815502391250716511642119204759629184313155183626652797785530961203880333179607151412256172135466743404328932016497472420524900802913613852750422074416380867460458791325934333119719637766884903410183733705279485505642268295738057747334464044614500205242776548752918179532597512830868637721969599910389470149924507044217702383732287956305315891746933327097857811826711367383891886010582519299193308314475539806392592266876742201271458572403770108419219330611273916167347155112219473040195976950775164084590049107600978507237719192587949078394107697154254868028041303001942967047676823927615696017225199519984459642950969934745510189910701569955495413587920296021767244898610328879826870272004568915838000893454577907076893825114238616596255388354376627643833157604710505252681626943157270695070690245199182869107955931440163393533991909784614266190904127626296132715712092837121639709668684434877694117657706342343212083772183497313412745138970573402343635158740275870506449304585990873377628714001736590390547055473265247796340129998186873498897653152294516976685252155321923668858240760435160859970147603773363670954014467177903849115256309573595778382405933364075532390149345546727401140245321264830957573935034981984564437926640359987828230915097256322952995104568547114637908012251727843215559184926158259776204853321556339066534181708436091262945017448870963518297597696617343820030159394621655360674682823773497550114769645221097949499492550548415353741454399009166458338246460114179478298400001805711736144017438523301633255562006938272654325695577454368255216640597039228542921005416545300857674932216184274482973871497625800903422294266789764612146500591501742501834718928595943185566189542778256284291426235744326792307126578445637858892192610591518577730542638256530213680794311101189228306635456144723339427214225564217325233946871621877520400385) (instOfNatNat (nat_lit 150639796593579412627940591821117376013264652102570014985142209269001062254833313190466205417478874085769643004467930496242769977295142820089126748993505832312355318676036124177568825203492091973911968232250550460946728236551150790893491498096988639062577324123437657495452299012062353909569566335710798145259921380822920896040484382881112371857576847925956184824453209459854091824619298808921776786582309216765719083791924766139053867002676499236985593711309261352484967292764437971467883705988421389399660668099754710020558917555543685618047841981765896262393657795203966059809794309859657219062820231603917418123091229935441108518529383158290714505189547978956723420607232620889387229035048832229981268230250634058700930641943618370822661980257276900039695820777687685021020668727854828689612387862623449843815831746352654975513000283838091298222055387058418213174636844966725874888208937016019080026749545135911261796888027490635169773644616705236230072655273527051174812891011018641113075477626641496400323365276337267815502391250716511642119204759629184313155183626652797785530961203880333179607151412256172135466743404328932016497472420524900802913613852750422074416380867460458791325934333119719637766884903410183733705279485505642268295738057747334464044614500205242776548752918179532597512830868637721969599910389470149924507044217702383732287956305315891746933327097857811826711367383891886010582519299193308314475539806392592266876742201271458572403770108419219330611273916167347155112219473040195976950775164084590049107600978507237719192587949078394107697154254868028041303001942967047676823927615696017225199519984459642950969934745510189910701569955495413587920296021767244898610328879826870272004568915838000893454577907076893825114238616596255388354376627643833157604710505252681626943157270695070690245199182869107955931440163393533991909784614266190904127626296132715712092837121639709668684434877694117657706342343212083772183497313412745138970573402343635158740275870506449304585990873377628714001736590390547055473265247796340129998186873498897653152294516976685252155321923668858240760435160859970147603773363670954014467177903849115256309573595778382405933364075532390149345546727401140245321264830957573935034981984564437926640359987828230915097256322952995104568547114637908012251727843215559184926158259776204853321556339066534181708436091262945017448870963518297597696617343820030159394621655360674682823773497550114769645221097949499492550548415353741454399009166458338246460114179478298400001805711736144017438523301633255562006938272654325695577454368255216640597039228542921005416545300857674932216184274482973871497625800903422294266789764612146500591501742501834718928595943185566189542778256284291426235744326792307126578445637858892192610591518577730542638256530213680794311101189228306635456144723339427214225564217325233946871621877520400385)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece304_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece304_q852_oai
