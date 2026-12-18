-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece347_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:37:35.709503+00:00
-- url     : https://prove2.me/submissions/0773d43b-c6a5-4d78-ba94-9698aeb16f57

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
private theorem piece347_q852_oai : Chunk 11482719288 11509500000 :=
  certify 0x18002f8002e8002e8002d8002d8002c8002c8002b8002b8002a8002a80029800298002880028800278002780026800268002580025800248002480023800238002280022800218002180020800208001f8001f8001e8001e8001d8001d8001c8001c8001b8001b8001a8001a8001980019800188001880017a1a6d28cec6b6b71ee2480b55b30d81f9faff09049029ee90fe3572a3e47f19207ea2ac4d9636f63397b4b00e9c50455aba4d513c49201c73b7b35f2e9bbf94dcb02000de0005a90f1b9cd53b39a37bb920322532ffce9a0cb9a132407f3d5f6b7e05c787c419600ad9b07ff21d4c157adcb03cc0719fd740ebc70fb9201ec7a48e55d9bd7f4772409f6dd8373e8340f9f5e48183e64ec9547a4424dc503bc71087d91256df05e3816fe262fd7c35263ffa52c0d2d2bfc2d8e527fc006481309e71873606de21e1b2c0bedcc86cac6b0ba110e4810009b0002bc2708207c99cb4f005c9031595d2a3a3f89a0cfb9202b02d63dfef04633d2d2402147664a7ef0d55e0f648119bb7a8ad4f0a23905f2c01f8474ee7870315a29e481988969b4ddb580324f1c0c9f6084185ae0305562814a69bb713a6c0616f11c01667e06a9bce9b8d9a6480abebba791cd845bdeb1c0c8d1292c9a980a916081000b500028eb5b5aba1c9f8b0c31c90148baf550948c94a95fd9a0317e774f0bee062de8dcb02a2806407e5bb7b281a3809c0b3dc03dd1c917f8c902692f6b3fb5016cdf2692069be0d2af5268ded91d2403dc92bb44bc1a443f8600938da677158d456f67240df43a1b67bc04aec8d8e04c51ecf4933314e1f1f24078b924ae3ce4bdde5e2817cb37d3e748ce18bd013f5b79b4775e9b4da992017cfa54ed4adef857f140f5f67e1434a0f827601b14fa45ae8a184157b240448625aada38d1dd0e280e93349a52b5678b9cc50192f0e1ca6877369a0e3816d3e7e4dbbde965ab11c045fde03ad4347664e080acb97379b47653673d1c0ce3a6e0a90067e693b8e05449d3f17e55b44c4c300dd093e062d50b00f089206104d11cdd96f101571408006480013913e4b6f8792665eef4960063cc5c15c628a2e1c3240d6c8e891442528aed38e01d3a48776f8a42c802d24065732b3feca49e1c80fcde801b78c78e85a54900dfe9dcf07aee9a3b82043806a97561c7fd2c03240329c9f2a413d70eb206480e34025a8fcf3544c951c04334d26c646a11e4d860622741709ef0983555140653f65895cc522f2a32480ac10af68fa3f2767d4502001b20004a562085c9f98f42a9ca25813362c31a1dd534bbe432c055220e63930b87d8b8de681e137bd23702ea4393cc90372f4ad645dd1bdb8066b10c5be8cc7de9e0f2c0858908089818d430638e02acccb129766f43c52c703cd458bdc43f9300e3e381f16517a0790f68da2c503fad88f13442a0d978202bf73ea717e549b447d240218929adc906f14e018e015354a7fbc44d859b8324007f802599e67e29f978e01e5d5bd4bc2deedd63140c24fcdd9f9ba74b14ce480cd6394c4df84d4df70c0c44841cdff93a7237e07cee18287e82851fbf02669799e5cad9be6e18a00dd15c56e59882183f018ada2ad1a1e31983e180d1ade4a4faf4291ac11c08007280027800308001180002800008000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11482719288) (instOfNatNat (nat_lit 11482719288))) (@OfNat.ofNat Nat (nat_lit 11509500000) (instOfNatNat (nat_lit 11509500000))) (@OfNat.ofNat Nat (nat_lit 2128645401977311296616496731737799861231264857674254020479219654257722294972149664326803801619860726495148860317041134107617073381085622867784515294003078340214230254493517467359218865213146866812735394183545538290088232793542044606633588213029873870951673998973429896465426471039542907496467305692113567113732882667280462707595833389881595136114014099718081382934283602628518738349365648379437015710393208317891119816915522761308382721864683350792333460804170306928810967184692973386829374508983808275244729503734376685421497664936798075640608308042198757181604603378643437250457126709733954013969626391700855021001543297469990346732611196534747756966060106083388864032574053098515837163005118275386179713796054542243801404646316184047314161610201816140007800199224989646329497062352978387839574850375659700626185436781139320438306004767898985141727082124526652896767938303000436978308861983398782502697307231249713150612724858546528372679543227910625673009693219727697155027357800049040415659285630019936690164270880848625936290796642457716333289627394205091837454422980053647351034218504599585448856765712306051206425395540722351117789880551728916696455524440116893388114450325251911971591565106402420294259818581120208391174890893453748709514953854884370440637843834710455244469460285136122696704783944051124908851604299107381264976812590349451232916886936836432070041545067491824039222762342971835718377139347404779537438490078307189196946278682143086213658321861653857625772503529035127933329329191114151042509247277125713474489484205491984585902913015168502456342602064431153920699739270500005727626436587346201036675760784794908080517924504364601222011013593468105699126407825846100964183066504142605135182104827424336477844445750473509503574578291931929483761990168821315491462135905014580789903276404839129823513171567508755618570324702052459058402966389882300484927733980388896732856231002982670040517187662469956874781057751078008198172382713914416115815263926929378618467081027755106902153972721849170201094498818336420074204188225544602487623310592595748938064609970178051986502930967170223709767563391694780694730868727959156602416224183430635586988153069229404592644536125097108309884289482102102290955745750216615412749800523351142295010236857057803997363420692792936075691153660759936770436522247834391125767560092312910329400360346861202064982245637825071837961430598334433293961182688394729861914066114942801671928009174508794330469560675744369513176012454078647122198750466925432610855725462061834518830264482922422864210285320152100776299805631717075725209006837647145245949531783922704200797985761820154321444757538890272212964967002138724740358677004131220482286711790489805021579671169347876335157601651717270548634998000071477904192074791335235507882432213538970892406206809882660626801275237978007353024512367742059882741762) (instOfNatNat (nat_lit 2128645401977311296616496731737799861231264857674254020479219654257722294972149664326803801619860726495148860317041134107617073381085622867784515294003078340214230254493517467359218865213146866812735394183545538290088232793542044606633588213029873870951673998973429896465426471039542907496467305692113567113732882667280462707595833389881595136114014099718081382934283602628518738349365648379437015710393208317891119816915522761308382721864683350792333460804170306928810967184692973386829374508983808275244729503734376685421497664936798075640608308042198757181604603378643437250457126709733954013969626391700855021001543297469990346732611196534747756966060106083388864032574053098515837163005118275386179713796054542243801404646316184047314161610201816140007800199224989646329497062352978387839574850375659700626185436781139320438306004767898985141727082124526652896767938303000436978308861983398782502697307231249713150612724858546528372679543227910625673009693219727697155027357800049040415659285630019936690164270880848625936290796642457716333289627394205091837454422980053647351034218504599585448856765712306051206425395540722351117789880551728916696455524440116893388114450325251911971591565106402420294259818581120208391174890893453748709514953854884370440637843834710455244469460285136122696704783944051124908851604299107381264976812590349451232916886936836432070041545067491824039222762342971835718377139347404779537438490078307189196946278682143086213658321861653857625772503529035127933329329191114151042509247277125713474489484205491984585902913015168502456342602064431153920699739270500005727626436587346201036675760784794908080517924504364601222011013593468105699126407825846100964183066504142605135182104827424336477844445750473509503574578291931929483761990168821315491462135905014580789903276404839129823513171567508755618570324702052459058402966389882300484927733980388896732856231002982670040517187662469956874781057751078008198172382713914416115815263926929378618467081027755106902153972721849170201094498818336420074204188225544602487623310592595748938064609970178051986502930967170223709767563391694780694730868727959156602416224183430635586988153069229404592644536125097108309884289482102102290955745750216615412749800523351142295010236857057803997363420692792936075691153660759936770436522247834391125767560092312910329400360346861202064982245637825071837961430598334433293961182688394729861914066114942801671928009174508794330469560675744369513176012454078647122198750466925432610855725462061834518830264482922422864210285320152100776299805631717075725209006837647145245949531783922704200797985761820154321444757538890272212964967002138724740358677004131220482286711790489805021579671169347876335157601651717270548634998000071477904192074791335235507882432213538970892406206809882660626801275237978007353024512367742059882741762)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece347_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece347_q852_oai
