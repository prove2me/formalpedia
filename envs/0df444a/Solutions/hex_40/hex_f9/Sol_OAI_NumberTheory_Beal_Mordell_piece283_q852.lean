-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece283_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:34:46.645249+00:00
-- url     : https://prove2.me/submissions/05516d98-f6e7-4577-8b64-23b2c131c99a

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
private theorem piece283_q852_oai : Chunk 7709845345 7710469344 :=
  certify 0x13994631b1b614f6b536480b48b1d9a37eae3b903effd3c915aca657207531129ad910256bb003e0c1eada2d8c1720654e300e23f8ddfc14302bf2a46bd81272e1d8115370d32b4c072c6c1004e9c9a76050f620104f8a9f440ae437014802e3b399f4dcc8a9d3a9806895d4ba4f807fb8fd949b3d450671d5a4f0643cb207fdbf38d797a280e3e50c573d790dfa1902e3c02ae06832afa9d4641c6e3ed5cada1c0957e36c18602d1511f41b3b1fff8b76bdb640cb6d23ee545d42dc7a51908a90661b53bd8e72c061628a5c20d07abe6212a8815ab1583979ea3738ee60059e445cef0a82636580a9d854a9d1386994cdeefd501f84dfbeef7be769ddc91bbf5a379267fd3f24059b05b5b42b213d96431da6061907250984144d3bcf3d23acd9a6fb52f1a480b7b0ebf69fbc53680f01d10011024c8908d1778ecfab084b95e8c17cc502762f1b7abaccfd5d80c250e6fd2cfde0de4c32c0aab426ef5222f65b22d60cacd7c87e56662b3405463941d7a6c3322e080c2d93266c13c1920b28f3c0febf6fec1494586c927cb0905db9bc553f1c0d12619532afc316af86032e561ff586f0c06b514056a51cfb0594697ec69eef7cc6af411152c0ea519253b35b29847e0300aabf878a401e740d3340fb5aeb97d05d667cb56d5366419d385b0c062d8f1f671f9533f95d977ae0666e89316c3b333cf3e6687f6794c12ccd16de481f17bfe71cb4aae9a3d6250ac7eafec586063dc4eae5aa1a400def251b977a0876b57591ea9f7c3d332b56c62a53e18511b1a247640c5174bbae8127719e7fc9aaca4e7cd26019f31fcd51113fb31e8da99a4aac400a78bd336220e149038a7caf27fad55da3c846699de44608e3c902a9cdebfe8ce2ea55f816f0d6ba3c70af231f5353f277bf17eb70e015943d3287695ab67d8d05ec1acb01e1199c1aabb5997ef26714fc62e1a115470249feacd90ca5de338205cac109a3493196e00cdd365b8689a42fdd6d1c784dd2aed5c9a22722bec1ff3a47bcc665902259f72e4f53e069f5f0087ec6a4c1325558ecfed5b2377ebebbe53c1d2adcb3c27acdb3b70937e4f03184a863b8bc9767571bde7f7b3296e0b2acd03c82747c9176bc24621818276ec2767fd2f109d305476e14c49aa7bd33efe16ffcf57726b4ef7ad01fe2f22e53435702f6a3befe5a1aa69f62eb12b993ec65db4f7f5479543f660c363a207a37ceb9808171c1afda22c75ed1024ef8c7159eb561ae37071fd0b56f587f6c703570fa94c1cf1f6ab0a6e0abed6be617eb625c77adfc295b7907e2e56d3f64a6a28a6031bef560de14ec3854a01f85fd7071902081b0537f4a8af6abc12805d4f811496acaa213f718c6bb99bb2c3da910ec691dd1039ed25739e260196f9249db58c0ad43506c502ba2c047887009f61c603a3139c40445a96dbb735bf3a97aa7d07f81480ca2c5dba2007a71bf65bec6c38e0dd14bbeb28ad6ec38e063085548b2e11e923f0346f11c5b02f1e9edc3d1bab48158220718cbd22134ad6b533a75ad821b788c3a52a6a81a9418c3d5167b0f3057e9ffbddd603de1d92002b794d137f1e16ef40b04629a01fe256dd04323a73af6e237aa953e721225ba9494aeb2fb9be42205c7da205d61b4db5f7d2b2ed9224782f6e695e01f2381756e08c21f5515fb940f6b5e2125d40a6b446ff88ca436f95700228362b37c6a61e1530a52a0cc78c71751240abc5892197d80119dd602baf2b83efa2201fab24f29d6953adf73504dd6e653a1504ae030da43697042ced3bd061f0fdaf3c63920b296066989284ddc79e012e0cbe11a564bc3a56bd14938855a88af8e9657717376402fcd7033635f406a4f7d69e2d0db653fe5092f93b9240b69f2fd38a5c26107e062488bf5fc79ea0ae28ffd3d04c032d1cb1cb5b48cc5fd8a41a37cdf89dc8465cfda259003f163fd401f5d97b9b7d2b3974b8ff4531ccd01186608d3980886a282019b5736e037dec40333f894418d9a1637e05a4504687b2a266d0fec1356c4483fc45f878529371e3d6c135ed5d9b0cabbe856c6516c0d22b7c2132f3bda7c4dd26f76903d1985e28cd03384fea12737a571790e69ab193c67bc03071b8b2d122959cf6dcc30369a5da6a8a6a813b358cdc2a845adbcc06020301e3959920f0330a7174920685f375d9e94c816f40ca2c5ba4c6fb9bfc7d65ea4690f625c7240d854ee8d7eb63b50e5a708e5d82ee281f2f55e20ba32c6dbc87c761fe019a8b7f85079e06a1a277d0032ad3a9c302c489db5d8fe7f5487a925eb3c6141c156d06b333c0b4cad79973fe49b67185cab0d1ab80b5b1e5be9717fadbd9141dd9e59c8b7f74b2668151a1bf41bea85893d4decbd825fe5b32ee1872e3ae074eb6afb13d391eb52eaa2ed8bffdb03a5ee10b833b3669fbabd5a79b78e5a53364f340bafe75c208f0caa5ace28a4a29a8780686225a4944cabb1407ee01e33b7324578b0c6b8083a3a19b31884adbd2e9cffff1c017e9500359e05dd884c79278d1535e0f9526f407bf95c8848714898b4ac94fd4ea05365137f40b8b5b0053c35a95f1b7cdb7d55d79503f8e410d4c8ac854672ff7cb0645993407266d4a02844b246fdae80b663da59001a0932c75ebeb5b7db879f99a8daea4b350c0ac4191db21fcac121469a82c3b85704ef1b16426df6864ad30950a6a7a5d8353d0bb65b2018782416faf3bb2f6a4802cff76b19fb4707700b02fcfdcea498c33d2b95feeb53c554de09ee3afc3b3ef56c81cc687243d14d5adbea521d772b7ec040461de8e6c2b8f115a2319470aad7da86c4984faa4ed1f9f132734eb2c816c1ed43a1ae4fcdbe800477fff0800b88001d7fff77fff480002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7709845345) (instOfNatNat (nat_lit 7709845345))) (@OfNat.ofNat Nat (nat_lit 7710469344) (instOfNatNat (nat_lit 7710469344))) (@OfNat.ofNat Nat (nat_lit 91082903008336782518311760331144835697072560699995318468285752284490743975601807984881755245005232734798621219165185209751216393843020693384934432745720299626768154350797724203698665407069799885248358196456455597241222621044852117100854985417947778938285783939667370953622034696248393708004410233720727966345852350124625013525140539181322697885059339797977915871979380567942765980262531269706501496629535450416718606719560559842568517781013568382370606742444458418973865406980476231070108222401133226683614358019515155604709357479027511765843194307224864005185897499339267405717211362284446805631974156531456395611839807914039340991362494353141791165234447302478701879299562814494862198964765999400812838894243796033444951908878991695232883186572872831582747151832880289757518129277902382340839857979975926774619007212675492196340537473657025798309432972575574825241613756545638366320316669227354562178040636019194877302302493434356655732946636650639364432038438436259056902212727736731274756338632295087303595399751115792492050348574568229195305044114460257170307127216843713996162494433606105884602424684120065242906160692699630258590122132267523090922444355124521247119041346125510640998430870649155379338697491195254224473139682024760577625502650154759295751529682022841974319119051091566208732905798472203972457921735800095165447157171976112490965329170543844474648238429049185456528422807067711886691082732712175857438337945551130452147462348011753853505330430671563810578392675284020451272773724768344556187181782566402314589977515096734411778588274267012342924836371347646387928976605211701962357959728236395604891400552969690799670843630454335980401713988648391366505508780043896081384630500351144989325910176489039774019361184680510354256093788362396265214081099218478920309677503249290368331689686163200848451630536240599705072795759769735661380919351435527560621599795604428082571923006540461296251604852052974456072194737829101646516837871216887943063519774618664346433602606038880508152242674438225221940854564715293255443335359104623105383535195818629223936764616221289888907658011753721759180677202695345335547232602402699278600185280006115710385469263210682871241252503958105160183306915233623321969372775800294631241118336047222178233676109109054437102472486831103784813073701738206228523828172802425795749092832507803980338297323523432699726054121056954558471817238721162337632143430443778520476870860949860131317240696863888205374221804835694230820885412813702213308847583359723132318857359576752915855643804100786889005175791479865248881107143454634199404774765024364001848614525134981965923445193060763839266889492370073514902585264862723269112632627219950238013501024557541499033291524784444752704393015966300262237710291153581336517153747478502531385553256353980596495502354127502445292642928186064155096694308222562795284384774537512470111514104063710345827137005497884645321984691815702654256463086275149200076335318520789661076090806650812636440297501043117358195435283132988691438579587139791518055583008568466157628936898689289125380506559747855634280043371869742792526257880487665059882215712140974563573522058393578282934183226504647391535679108833403681803693661410329095559707178821875609216053806143185338942719875006419652255057600104439698746411172636675591023845108526966707793291782752259807350065002998708220139948157798845343071009126194393889118183840077688901248123102595169456772992690970636744390568354354433808811177809035253371008428257071315452403468049717228395070195521712208796986268811151492962353500337478830676134984019059763583856839711814912857445521537081075563615219028367374265628519193364206782738500525636761939460002970036869163429273734729615051547480330153106981123327185377534922304127603599729660343159109574766062252265448585555798034190438450213569325747339975486735600991347868143135484650417577881577349116584345004187984416475626643157792473043483069132986762231608498894641802984372448041549548586596637285240512226885228546119035369207681020507168153999346847703269613670205707134571388560578815238245554286887527832560599943356338318508687221113296583204779514699956672755444688544115556495757179100603740972690524104370089535241364436680490146809829225644751794031939579151497854557555428108317333559827355575447675088922936572382945899238852767756444663124216336027769736326357347178873629208867260095266919298867113375634403292882630068759270467205411715265451777547028513265587867894469664915062525998554809985921268036714906985136870126479884463587622131341860532201535936253793737643916522906277935504742086489014402137874296056170692013863737400995933907163265293158768632967863254722462264501547294429205158228125466720657855820020238979259099914960710108521917622298707975989724179995488071661173147920583035384153405302119187349961367882445146644782418881799161534631775130234351255306590545979025228378726858335814410846154178607684123630675427329) (instOfNatNat (nat_lit 91082903008336782518311760331144835697072560699995318468285752284490743975601807984881755245005232734798621219165185209751216393843020693384934432745720299626768154350797724203698665407069799885248358196456455597241222621044852117100854985417947778938285783939667370953622034696248393708004410233720727966345852350124625013525140539181322697885059339797977915871979380567942765980262531269706501496629535450416718606719560559842568517781013568382370606742444458418973865406980476231070108222401133226683614358019515155604709357479027511765843194307224864005185897499339267405717211362284446805631974156531456395611839807914039340991362494353141791165234447302478701879299562814494862198964765999400812838894243796033444951908878991695232883186572872831582747151832880289757518129277902382340839857979975926774619007212675492196340537473657025798309432972575574825241613756545638366320316669227354562178040636019194877302302493434356655732946636650639364432038438436259056902212727736731274756338632295087303595399751115792492050348574568229195305044114460257170307127216843713996162494433606105884602424684120065242906160692699630258590122132267523090922444355124521247119041346125510640998430870649155379338697491195254224473139682024760577625502650154759295751529682022841974319119051091566208732905798472203972457921735800095165447157171976112490965329170543844474648238429049185456528422807067711886691082732712175857438337945551130452147462348011753853505330430671563810578392675284020451272773724768344556187181782566402314589977515096734411778588274267012342924836371347646387928976605211701962357959728236395604891400552969690799670843630454335980401713988648391366505508780043896081384630500351144989325910176489039774019361184680510354256093788362396265214081099218478920309677503249290368331689686163200848451630536240599705072795759769735661380919351435527560621599795604428082571923006540461296251604852052974456072194737829101646516837871216887943063519774618664346433602606038880508152242674438225221940854564715293255443335359104623105383535195818629223936764616221289888907658011753721759180677202695345335547232602402699278600185280006115710385469263210682871241252503958105160183306915233623321969372775800294631241118336047222178233676109109054437102472486831103784813073701738206228523828172802425795749092832507803980338297323523432699726054121056954558471817238721162337632143430443778520476870860949860131317240696863888205374221804835694230820885412813702213308847583359723132318857359576752915855643804100786889005175791479865248881107143454634199404774765024364001848614525134981965923445193060763839266889492370073514902585264862723269112632627219950238013501024557541499033291524784444752704393015966300262237710291153581336517153747478502531385553256353980596495502354127502445292642928186064155096694308222562795284384774537512470111514104063710345827137005497884645321984691815702654256463086275149200076335318520789661076090806650812636440297501043117358195435283132988691438579587139791518055583008568466157628936898689289125380506559747855634280043371869742792526257880487665059882215712140974563573522058393578282934183226504647391535679108833403681803693661410329095559707178821875609216053806143185338942719875006419652255057600104439698746411172636675591023845108526966707793291782752259807350065002998708220139948157798845343071009126194393889118183840077688901248123102595169456772992690970636744390568354354433808811177809035253371008428257071315452403468049717228395070195521712208796986268811151492962353500337478830676134984019059763583856839711814912857445521537081075563615219028367374265628519193364206782738500525636761939460002970036869163429273734729615051547480330153106981123327185377534922304127603599729660343159109574766062252265448585555798034190438450213569325747339975486735600991347868143135484650417577881577349116584345004187984416475626643157792473043483069132986762231608498894641802984372448041549548586596637285240512226885228546119035369207681020507168153999346847703269613670205707134571388560578815238245554286887527832560599943356338318508687221113296583204779514699956672755444688544115556495757179100603740972690524104370089535241364436680490146809829225644751794031939579151497854557555428108317333559827355575447675088922936572382945899238852767756444663124216336027769736326357347178873629208867260095266919298867113375634403292882630068759270467205411715265451777547028513265587867894469664915062525998554809985921268036714906985136870126479884463587622131341860532201535936253793737643916522906277935504742086489014402137874296056170692013863737400995933907163265293158768632967863254722462264501547294429205158228125466720657855820020238979259099914960710108521917622298707975989724179995488071661173147920583035384153405302119187349961367882445146644782418881799161534631775130234351255306590545979025228378726858335814410846154178607684123630675427329)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece283_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece283_q852_oai
