-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece358_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:37:49.356554+00:00
-- url     : https://prove2.me/submissions/f0bd8c07-e384-414e-968b-317008b0f29d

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
private theorem piece358_q852_oai : Chunk 11606572552 11608396200 :=
  certify 0x1c8db3b33ddbd1d24f86075ae9186933c18c23f00e23a42052649dd700492077d03e0f7944c206f40f5263cde691670a1e81529a6f06f03a5c5d645037b733b1a9d2929e6f929a067d1308ec5e19ea0ac30155cd55c43cdbdbb72cd36aa007c0d91287c4a6d3c3aba74e293aa2364578e022f3bb51bfc231b23a47032aec76a92f78169bf18e8695730baa583cdb340de39e87864eea07328607bc022de1fab0fad14576e76732b0fe899b325c3a0a7c352c720da76268653c19063440c684b04d5f36b5175ee4e3f85bed1e3d93bd8274669d61f0bd498052a72dd42dab4041c7cbbc77e24ccf00f37e55e09ce9769e68fb7a9c0c82ffdb4503594d3fcb5114c5a7a074ca9f25a26fc54937b7f462e91adf8212e8aa97b332b155ddd22aad11f7eb240daeaa77efb935dd69d831690a9116270bccb03d555a5d70bc7c77d375aa3b751f3478612b88bb91aa15e15287b46d183b6fad2caa01d2e13fae82a332ee91734b879f1067f97ca5802aa51482418d32b1c102fcfdca50a8a4a9288c909eb3cd17752a2491da59908efec44dd0d5116ffa1881664818c591eb68b64bbe8003e7ffee903e34364d497d8adde4819e765e0dda06d2c61e12c052268eba882ec38a718e04a74bf6e07326cda8364b03d4ff84fba9d6f59748a02c1e081e4299e93da53240d9849ad1e0c97b9808605b972e6cb6829feefff240231f7cb7cb929f274524814e106f73d450e10da31c05fea927a3aaab6ee878e031e2494abcb4a0af384700cc5ba245b5d6603b58a016c77c36dfb32507904080d4c0b29d15b1e7f18e06097e055d9e4e0363114089008d40f9665c1402280b40b1f946639bb9c70c068512ae71c23fb51e813d3804f85e81f9f530c0d0ea6d0b813b5ace2080a453b2c57e331f2f1a32c0301648ae0e632a517e02075c070fcfb65bcd64701061cbed7467746a06f9a7d50fc0b493937d240e765e7b03a7249dc80d35347be3adbfc43d00e32873cabfbe5d7206d8326a456e85b0ff914092b46e0dfe8f3b1c807a653946622362a2c4502c6dddf61dc93bbf8218110c56fce7c155fd71649029818ce931907d65482027e93cc0983d7a936d197954094b1fa3a78525c6ddf0ddf360c40fec787c5240b1aa7425d3bd75a27e0250034aea97e13f9bf1615303d90417a0c246b69c64461498ed2959e7c4300e918c6a0010386a027603d807b4e4aa254302441f1abbde156b88ce34bb58618e25b0c0cb2d048ce29bf8c9c41e5a6ce29e570e7243ee3ac81d9fad3535c49cfdb7035d5d6581ee5cbbc3f4fefeb8ff40ebba6aabea8ea80a9203fec931b809d6266f40dcc6227cde95a386f99d26aedbd5c50772dc5806a369d45adf906a31e03ef585e781c26c4bd72ca14b4e705361a25a5360196b89206d2cc070a9c3cc6c3f03c13b6cc041765ee3133862be49e8ab5ae6410e1cbd6e2a53c196293bde3be201502881b5ca17e12a35434ef7d3bbb5cc0d160373665819c3916d19de1e1390381d7301c52810a4a881c54e84b7b5203e0de7893ac439e068e3961b3f89d8d3a9ee770d0a61ade4410c960653f86ec8dbd23302be83d8391f8963fda789a06aba4beb82c6d1ea91c994566047748ff42826eefc861cd69062411bbfe9b0289b26d100fa28a4062cf76f71ef76b8364a18eb2c03f031d9d5e1c334ca067cf910152bd01fec9de3223ae482881cbb854a4a8eabe14a029b1887e700998607f607b3f6fb9a33032ab11edb77ec9e6e2181c1abe1794d7c4c23782fd158a3615ca6778f2009a834c56a8a2fdf52cd899507d6514c02fdf4fea199d061c7f6f0c29d9ed7fe2dc0996a506e35da33b760730d73b4f4199c6324303a81038835ffff1e3a5c12902c23ff96267c0d2cdb265fd39b951b980b191af5dcae00954a8eee753432f820da673c0552717202f7fc0f765cfac83b006284e433947ae8f5f8a065af56d68f3ecc40800737ffec4570ac2b47eb3619f7d96053ea7887a7cfe1dd7f9cb0306379493b20f2c6d8206720e994a05626e39b7240d213639c8413d0d64d8e0119f445f656f3bb55b140c5b5869411f469e3168e072a48714f6ce8c046d140cb8324c85ca256d37e04be3eed33b9c3c2a704092a96864476f8083e080beb16e99acecb0d10312c0800738002d7fff97fff580003800018000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11606572552) (instOfNatNat (nat_lit 11606572552))) (@OfNat.ofNat Nat (nat_lit 11608396200) (instOfNatNat (nat_lit 11608396200))) (@OfNat.ofNat Nat (nat_lit 45336273124912409047164541493980892310778957033442316110166378939464156392367366174905614796036088120024436539734687722655830303067960830718029986912513171458395440201866477445545639322347805766064293080449526624632179061925859012015254484526366922995251924096239319403572311990934018138741803213387426320437982323361867179219322563584519275689976707378524537796828770557824986280588169866064360943820172488785483511391633980424017070292217000359366346778100075913139546084407694723551577598983509715914272544287875248090618134990553606283852850868586942776666801873028021453482110759999065877953354591489398370732824518442989556046791443903782844679453476329369669193795607244685584729650488551911320959490237713552142044837047201852789696223965481119342813586609597955634480659315476052139176987851510714361559129782944061139227466887700078113712401596185455013227148279675099078898214238384250977449164453867544698418919048610235271832472087851527102879225360657742980020520014308654315170205581586274798473145366494535919986893638712246505848167501722744889645140739520292945719401415079025719447328616173082631914744544489537048830389388910288281612060134186926923532026384443561136541508587059231141433346906725475232923945423768932205334400396769255893349155097479437902739131910258545973983842784207442805959134886113794917388611444598072371292011190450664165832889513520290522142084925628177874419776091422647753947060209379001694497652966663326954949495690112421974433510300482201204296752488825616523998988485720128721898774463755763336664305363333136497491394235142657493086168399610884862176289662847600943041976920091113811257765736061984339259209293784600462116842618880404174141762299887474505946628671869060108619640638952732731902477610069768078038433399266056100194156527747522203723803051225934321593067685307010265718590680807916938777699421485209590961139415347825236193698083092252182216954708715949693589582151318285273237532192129419097735383474721361133064544714805522246795392764302165398482767935043776581401357035294383649731240903971136286914933769368024182854999531250361430774633245494412648851070026505258698797905269256548065542221530969925109827226099896836728775090398903997111374852213243134598150981639296218350896550023087424762278272642188967271513532277483880074013177795235024942449261024018739782106614164889183294201653763479683533760261928218313422264057089945394693549305965519225151169037502345050431689688108881488682040061477698778757024864653888498411763462253734861030536260167286276250368297732370720884614391783172005800650109055282396106757394886052626916078268180449885326683773694222396728018013869221563450389435595917824776740594058363871003247803529721328445786936388926826958088435673804718297853193215344027963880152526239940998445021949750340915686052513306524305448979018718233062783564532213975618791951312460097985066471057701608028982257878575168996031934464959429109615954562513661993429555991785168203930384254816209251976541507922236894742006625439041839840348259865839175024523798999595293486329557027368561758177062625375886056740339661524195535945620392878148915402413873980041721712091220940486649096398042119833603760851913814252111585373593028281675329178336467976133397528031083095090363539239643940605829463491353152706086796880605365615419381397407967804400153117635860206509126193622253536664776476978074318323418180605439737602456023377091608689382246883599636856194589447327585666160624596737453837298476882731996957928569108671082715190765403192542619079395002234522945249884741995969322011031949109391172746952724199091919509125353527732668345058327522188457040965890981284521882433821401398549805307617163746833363167145624932993570267130910079219169384464386) (instOfNatNat (nat_lit 45336273124912409047164541493980892310778957033442316110166378939464156392367366174905614796036088120024436539734687722655830303067960830718029986912513171458395440201866477445545639322347805766064293080449526624632179061925859012015254484526366922995251924096239319403572311990934018138741803213387426320437982323361867179219322563584519275689976707378524537796828770557824986280588169866064360943820172488785483511391633980424017070292217000359366346778100075913139546084407694723551577598983509715914272544287875248090618134990553606283852850868586942776666801873028021453482110759999065877953354591489398370732824518442989556046791443903782844679453476329369669193795607244685584729650488551911320959490237713552142044837047201852789696223965481119342813586609597955634480659315476052139176987851510714361559129782944061139227466887700078113712401596185455013227148279675099078898214238384250977449164453867544698418919048610235271832472087851527102879225360657742980020520014308654315170205581586274798473145366494535919986893638712246505848167501722744889645140739520292945719401415079025719447328616173082631914744544489537048830389388910288281612060134186926923532026384443561136541508587059231141433346906725475232923945423768932205334400396769255893349155097479437902739131910258545973983842784207442805959134886113794917388611444598072371292011190450664165832889513520290522142084925628177874419776091422647753947060209379001694497652966663326954949495690112421974433510300482201204296752488825616523998988485720128721898774463755763336664305363333136497491394235142657493086168399610884862176289662847600943041976920091113811257765736061984339259209293784600462116842618880404174141762299887474505946628671869060108619640638952732731902477610069768078038433399266056100194156527747522203723803051225934321593067685307010265718590680807916938777699421485209590961139415347825236193698083092252182216954708715949693589582151318285273237532192129419097735383474721361133064544714805522246795392764302165398482767935043776581401357035294383649731240903971136286914933769368024182854999531250361430774633245494412648851070026505258698797905269256548065542221530969925109827226099896836728775090398903997111374852213243134598150981639296218350896550023087424762278272642188967271513532277483880074013177795235024942449261024018739782106614164889183294201653763479683533760261928218313422264057089945394693549305965519225151169037502345050431689688108881488682040061477698778757024864653888498411763462253734861030536260167286276250368297732370720884614391783172005800650109055282396106757394886052626916078268180449885326683773694222396728018013869221563450389435595917824776740594058363871003247803529721328445786936388926826958088435673804718297853193215344027963880152526239940998445021949750340915686052513306524305448979018718233062783564532213975618791951312460097985066471057701608028982257878575168996031934464959429109615954562513661993429555991785168203930384254816209251976541507922236894742006625439041839840348259865839175024523798999595293486329557027368561758177062625375886056740339661524195535945620392878148915402413873980041721712091220940486649096398042119833603760851913814252111585373593028281675329178336467976133397528031083095090363539239643940605829463491353152706086796880605365615419381397407967804400153117635860206509126193622253536664776476978074318323418180605439737602456023377091608689382246883599636856194589447327585666160624596737453837298476882731996957928569108671082715190765403192542619079395002234522945249884741995969322011031949109391172746952724199091919509125353527732668345058327522188457040965890981284521882433821401398549805307617163746833363167145624932993570267130910079219169384464386)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece358_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece358_q852_oai
