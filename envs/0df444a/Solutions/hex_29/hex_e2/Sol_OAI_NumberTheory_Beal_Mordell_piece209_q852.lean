-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece209_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:31:55.129175+00:00
-- url     : https://prove2.me/submissions/9407a4b7-d959-4d6f-bd8c-c67e20b5431a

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
private theorem piece209_q852_oai : Chunk 7546983804 7548131248 :=
  certify 0xd4fe1db12fad4fa347bd340b5ac1e4b6f6c17cfeaa668181fca001ac002d7efc07f23f60b2d1589201224813ffce4c5c6a11ce170c0ccc87ff1d0e50cbe7e054268ed1f0ff19d3fc302b5bde587c1e0d6132180d2356e2b26850c84fc0b7223c366e928f1a08604cfcab34e3ed87e15040ab2e70c97be25cb8686078e2aadbcbc19278f40ba87916c90352a11b6281a1ad5909e2455624d4502c7afc897e4923c121a3817c83f184eae124d090c0a9da1545d4386edc5e2801f35374b3f18a0f4fc0a542b75edc71994f042481686b25006b2aff1634500c998ad0b995649e7a05bd4a1f95eec74d31f12409e684ad8fab2aea9de8e0633655ed9303f335ab140b92e791b79ccbf62e080d27b486850399b84531c03ac930b726960c6ae080eff6362818462b48cd490310347afc73b6438f649204fc292ce9315b2cf7404b03a1fcbd23b4291232a8a05eea49c2c753c881059240b4c682d2fe6ae9d075896051aa594f7cc6a11f59140ca97c7ea021f55b1a3e480eb09e7e8fc5cc98878b2c0203eace00a4d672f2e281a183e710e85a75678c5011fb5643f098297edf8145b351fd863fc11344b4d0332b6889ce99e04a7ea380d36bd39b4cb9c5a3c792c0c2bf7e5ef69a0547f3a96071dbcf098de0da91844703fc2aa3210cd7435c7b920631a187a8fc3ebdbdb5240c2191585ac396da2926481d31af91351cb71ce53c900d334ff6a31cf3dcd86a580c42dbfb411cfcbd9f71c0ba5c6a2dc71038f8364a681c34fdecc2268c224eeb2c0e162a68ad8ee59112c8e0643b0018027e1de03394b036c566f7ff3f8458221818e99a34ff4324efe894902003ae00255d09b176848e53c405b65813b8cba91b4031b3cd072c0a2884bd26e786529f86057febc61abde018339373409ba237e7c577696e07e481d7978900bdf32edc0c02e10cfbffd88b4258e0542496898330b0388f14b00ae41a05889835639139203f46dcb9ff1a421702dcb0200506002a36492bdf54a639065bf6581507ca3a5b27a827c911c0b46c3456bf963d3a37e9606b819b4b977adb5943fcb0080c1363b1059a858f8a03ebde2c48f49d4c2105240b3285955b6832528ca09604b927df8b7eaa8457954b0291cac8dfbf4c311d8065e748a8e2a19f94d450252e0c9bc313d2077d2920498d3827a672a8c3031240b1372ea6df1f986184e96075009ea19630572bf4c7030d745f3d7ddcda04559205310e8c8cd7028799447029b3b67f1fc3117dbb6920580cbffb7bef1aea7bf240aa6088f256b97d802e280b8d555dd72ef8f46b45027297d1b7b076bc8021814aa0e6dabb0b33ee711c0a0cec223f8e315aad48e07212dafaf081b0a23f02aba2dc15f009affbaa3814e21a79a787355f4c450229c0aa78ad9d4b3061815c611d032e6be0a8fc08014b8011b7ffe27ffde800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7546983804) (instOfNatNat (nat_lit 7546983804))) (@OfNat.ofNat Nat (nat_lit 7548131248) (instOfNatNat (nat_lit 7548131248))) (@OfNat.ofNat Nat (nat_lit 68569152578748024736230090265913288381756744349203702931240597923032748113444232304420309553751151781021128082525617330933152237839469642268688418425328592284121442019754863315392661632387110190522951854061523588617054473101968939182763815646189617934303886926837777031539836165282019947645295800248325666210190271527521946454372074385923930898443928603902966914714265944469914007926211895698729071313696341367696033117586506305613216303164762229749728025730414205617359181679039185849567344772422621686128381026997654639349982180206377447239678600764800484351305433454185344570683711555390307243475757222408121356270078211110687061998102903737147194715258562642859629157568951887201738019026309455778491647296479025439852534367564477550170603244303003667696345111190678591803522434586561491818113192782889531345800082574495085138047271660229603785039242134306650555980176867552840672672953135872467901734302970065352979316615516163532811591191478575681490147767183373560476463160003233102185264716218039681829508522247153563227593529084150218477756024638798515755671528149017958771609611961236358352292625788809966933362340154095534607361708383699951685247713342852902749582670663010834806452887860690332959295783527215710987205675146357598649827371452281559764393694444918004847519850912041235849904335041084745324169194345172799332415713148758114513799482080089093989072582545779963987866777418603980677047569463098615212784311262935240509302023612589377180118492221816353507319883174829475793254402088071277021944899212729625690793197761099485756708314914218950064705428045434441790936598024992560534566487521162001913720955028058350047128389304525072949676400983409624273201927406989396628203356961340463992494353411689432870449658666605331451498231867185593981744816497053556260476478885477368120779987545645724189619792245080611258009900435465487848514491949670637743070973227759325134215823499067044882481024580937484941297560600579200206160675113950173294934598550251328140086352287995673295378862948651286684389834366842475156344601619917153324912123566378542585281194736621465709106055989055525747803228748305800449720033027886688547948648245883076513837846722862087517439006117815728319044794071305014099386271398957665885200147907517897574029044762891161073089932396048520354274490441300706764966118107844245865496204583359296065687586609364112855665245392504397046800503650648262171566541436737154103229125375685482460420097880642431390315826737133877893022320650347108368385) (instOfNatNat (nat_lit 68569152578748024736230090265913288381756744349203702931240597923032748113444232304420309553751151781021128082525617330933152237839469642268688418425328592284121442019754863315392661632387110190522951854061523588617054473101968939182763815646189617934303886926837777031539836165282019947645295800248325666210190271527521946454372074385923930898443928603902966914714265944469914007926211895698729071313696341367696033117586506305613216303164762229749728025730414205617359181679039185849567344772422621686128381026997654639349982180206377447239678600764800484351305433454185344570683711555390307243475757222408121356270078211110687061998102903737147194715258562642859629157568951887201738019026309455778491647296479025439852534367564477550170603244303003667696345111190678591803522434586561491818113192782889531345800082574495085138047271660229603785039242134306650555980176867552840672672953135872467901734302970065352979316615516163532811591191478575681490147767183373560476463160003233102185264716218039681829508522247153563227593529084150218477756024638798515755671528149017958771609611961236358352292625788809966933362340154095534607361708383699951685247713342852902749582670663010834806452887860690332959295783527215710987205675146357598649827371452281559764393694444918004847519850912041235849904335041084745324169194345172799332415713148758114513799482080089093989072582545779963987866777418603980677047569463098615212784311262935240509302023612589377180118492221816353507319883174829475793254402088071277021944899212729625690793197761099485756708314914218950064705428045434441790936598024992560534566487521162001913720955028058350047128389304525072949676400983409624273201927406989396628203356961340463992494353411689432870449658666605331451498231867185593981744816497053556260476478885477368120779987545645724189619792245080611258009900435465487848514491949670637743070973227759325134215823499067044882481024580937484941297560600579200206160675113950173294934598550251328140086352287995673295378862948651286684389834366842475156344601619917153324912123566378542585281194736621465709106055989055525747803228748305800449720033027886688547948648245883076513837846722862087517439006117815728319044794071305014099386271398957665885200147907517897574029044762891161073089932396048520354274490441300706764966118107844245865496204583359296065687586609364112855665245392504397046800503650648262171566541436737154103229125375685482460420097880642431390315826737133877893022320650347108368385)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece209_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece209_q852_oai
