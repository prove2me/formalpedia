-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece501_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:42:31.24499+00:00
-- url     : https://prove2.me/submissions/3d6b6040-7339-4f99-9485-ab82022b6f2e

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
private theorem piece501_q852_oai : Chunk 22741715848 22815046600 :=
  certify 0x25ecd4c77a2888c0c5cc90369ab8b1b0885f7ed166581000ab0009eac971149936d3ae9c103a726b4f6777235251b92065055642eb3b8b30adc701eb84665c1b4b25d7a061a5722deeb649ddbcccb0342f51d55c79b57516181c644d4aa9a669f7d5f0cd02001da0015779d2deb1ae6bba428be5818b0b6aceab645ee05bd2c08007b8005cb3b96c70befecd155dd960626bad1bfb62fdae3f034461583fe76015343b920797fc10572bec8f5622cb0382c5814d52e5e8e61fa58100101000c780ad3ec341e267380b5cd0200216001a757c6e28a7dfe0a0b5d59a06b3ef8f2fb4a85f10a24b020022e001c298ac0b903c2e60909e69a074dca08951fb6251783cb0200246001de0025a001fa0027200215fff95fff6e0004e0004a0004a000460004a0004600046000420004600042000420003e000420003e0003e0003a0003e0003a0003a000360003a0003600036000320003600032000320002e000320002e0002e0002a0002e0002a0002a000260002a0002593bc8fcbf0503bfd6e3803f2d66dd82e3ea64acf2c07f322263793890eea98e681c4f07a27b0c311078e4901c37227753a4fee4ea3e5816f770385b4ff14fcdf1c048d5f9232c838572d7a4813d512e3d4c21a4ee7132c03ae7395b51c09255446481e181ba272da95a49b11c0bb4b3448bc51d326348e069ab64b8d7b3b821423cb031f7eb81dd692db1df2381000390001100051000113f412040699c203590c9034ab7f51b9ca8ee45f80bb897d706b82bf9c82c900644724e8256dba6d7fe581cd887d6eec7fe275d0c901655f97a36b40e7bcab6580f4e476d3152c4b4afc03fa899152618706ef78e073fb43655307c64d03c70190106334d46054a6819202d2869742d0b9528d70cb02bb5056cb1918649df818b567abe5c9cfce0671c0512ff977ee5bf7c5318e06deaab3610888c4927c7030ce9f60ba3e9805c06381c89ec36e89288f06fc5015e622ab178f163558205a54abf357910a7edc302000be0001e000d20001d64f288d59f9fadc9212580c07fbd1494ce1f1feab2c08bebcb5e7e9c0e01c0896038eb825d3c54852154302724c3d477a484106d5e580dd7ee59cf58e3931ac502b120e1ecd7b20ecf0992031fd7666273744a2ba7240c208c5b7f337e651018e018429cf4e9234ce3bdf24071de08630e509fe24129602fe34e4d7c14911c9f4703676d77610c87c7750e3807a39b66e025a699323c9015ee251f1dec55a3ea181de6e352fb4886400891c0f123540cacbce358cd8e0322396037f96b1cf071402c324b9162c77f201860698905bc0fd373301bcfb470e770ece5d38a0147c88a051373455ec300e48686e9bd872c720772f7a61d7a579d2f9140503cf8278f4db87c7e06540e4b7df9f535290408003880010800268000d80003800008000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 22741715848) (instOfNatNat (nat_lit 22741715848))) (@OfNat.ofNat Nat (nat_lit 22815046600) (instOfNatNat (nat_lit 22815046600))) (@OfNat.ofNat Nat (nat_lit 661868093524419267076834533307424236489206770288258755015515786116335796806843631336946383451860168250621970813991714132466708003207750604874093631861790114109118766660060928002561934982999977818424931844554330634708519801665894574856213334263535131667974498435030364324107879123053484175003680214100139766769778747509620069602235226423487682236987074354908259835490157821360558230007535031945543832896332789366181031283120902009377448799027468737651329182170808297276104299758376263817241531141620374435443304986061782088871459614047493355702461540240777376670248171322861081390053072447331271007841415931537093745788714817800931430806574866777980214461009790300128628772528203761162680688246323986053038176248865076185365977881515116810087900273236732289030801776361433497913129355803114725879550431821056315813717919484481072114131004773269250559806559428440648439881183244412214498498760311261694355983885291221541787308572997186141468133842297986406696641227207383353437450200475754836256640665707986063869414879764059824854078198178286684120777627283437227486182065574121896716960938369860245857431943705612732478531488855333635980417250102831431915884034281676458657381755811651853240548371629270568809747442272952251505601004061773308807240920605761495425726006211366872614825427178692586486779354349528393715496479332222064385533621502951091541640840855535195780005436796750642574484393608374397680280142493642493485631219707169671480821014355747279986116763703761771900738669518156001321152982453552780722156866063071436448501987556714289892260411970645463829098040170064120945591150310438875960639167059992426433896393528629126719500717828564418428470741046831131805360449388759120859663951129380008607838694854423384117954070131643687947357025560113814721632644330773238703873793319565256047136428323726949286117301660530537911588847992879850221024245209030602952202895249907003901443835247004466892203340485233942025099312636849444995267161875117858338350743688631768407449176470283654760811479724666532624492177258220846042894260273084282792874893736710594721169837944877187220632920243598691420280586506352337234627601534794598770743935828670452296941574393819764729393180635796557051258033258560653863756102253985810159161475411732731461114178886244935251752393134213054339865260328936366327145934529441531455457675522431271408569113516802571907489920827303449025279687964946070019347783586302974265942078665192856350999111559690704815989486211844014085) (instOfNatNat (nat_lit 661868093524419267076834533307424236489206770288258755015515786116335796806843631336946383451860168250621970813991714132466708003207750604874093631861790114109118766660060928002561934982999977818424931844554330634708519801665894574856213334263535131667974498435030364324107879123053484175003680214100139766769778747509620069602235226423487682236987074354908259835490157821360558230007535031945543832896332789366181031283120902009377448799027468737651329182170808297276104299758376263817241531141620374435443304986061782088871459614047493355702461540240777376670248171322861081390053072447331271007841415931537093745788714817800931430806574866777980214461009790300128628772528203761162680688246323986053038176248865076185365977881515116810087900273236732289030801776361433497913129355803114725879550431821056315813717919484481072114131004773269250559806559428440648439881183244412214498498760311261694355983885291221541787308572997186141468133842297986406696641227207383353437450200475754836256640665707986063869414879764059824854078198178286684120777627283437227486182065574121896716960938369860245857431943705612732478531488855333635980417250102831431915884034281676458657381755811651853240548371629270568809747442272952251505601004061773308807240920605761495425726006211366872614825427178692586486779354349528393715496479332222064385533621502951091541640840855535195780005436796750642574484393608374397680280142493642493485631219707169671480821014355747279986116763703761771900738669518156001321152982453552780722156866063071436448501987556714289892260411970645463829098040170064120945591150310438875960639167059992426433896393528629126719500717828564418428470741046831131805360449388759120859663951129380008607838694854423384117954070131643687947357025560113814721632644330773238703873793319565256047136428323726949286117301660530537911588847992879850221024245209030602952202895249907003901443835247004466892203340485233942025099312636849444995267161875117858338350743688631768407449176470283654760811479724666532624492177258220846042894260273084282792874893736710594721169837944877187220632920243598691420280586506352337234627601534794598770743935828670452296941574393819764729393180635796557051258033258560653863756102253985810159161475411732731461114178886244935251752393134213054339865260328936366327145934529441531455457675522431271408569113516802571907489920827303449025279687964946070019347783586302974265942078665192856350999111559690704815989486211844014085)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece501_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece501_q852_oai
