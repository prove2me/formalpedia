-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece245_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:33:28.114415+00:00
-- url     : https://prove2.me/submissions/de933366-7294-4803-b596-04901d9d1b74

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
private theorem piece245_q852_oai : Chunk 7568549088 7568572608 :=
  certify 0x1b2f75dd8011c546e0283e47d65e7aac4e4083294e038f39382f0fa96079c2708bda04575bb0297f68e9e199936a5c39203cbb06a2e1c2fb26bf0202881bbcafb91980523484e6e093e1e3d021e17a9de8ed4dbdd80d4bf47263f273b33d01da2f4dc1e3f1117f823808295ce64052e635016a6e28b36a93ea8a8203063726982008fa4f40c726f048cb4cce376025d9a1ce6c2c8c37028648497c200979b805951ca17b38ac01ed1c64536689ffdbe2807a13f1140bfa92ff034f915900e24bfb3147a747dd7fad0e8512c023e732dc503cff8afe3ba7191b8072d93b4e610d6e00b396a196c03b87d5f830aedd1c7e53777ad0865e842a9075b756c076412b3c544c809c7e30513a7a0fdf8a07e3b56a5903f0e30557921d95b7c89f97c47f4e2a206d2fea55004136e636fe2dd5b7b8691d7752c8bac9a051c0351d116a4f254d982860215a0971c9b8e6c8e4068d54014d916708ae399a78d425ecacbbe61b9c5e49007085a2dfdc77e70c8201c9aea8630f42020e8316530230f4b5bf10591979437c30bf4ea5425b4fc901102f4d6885b0db26a801e3b2043873495e22bbeb6f0fd6a40c539af276591658083bac20355888a636303d1004469c5867966d97a663b3ccef328bba854490034fdc79f43f91d6f019a2980f97062b1c06230dba99e649e99e54bb72956960163230be886c3b9e94155440b2eb00e8ff5898725658b14b7f3f42bcc11c083af0c10413506ba60806574cb35a9a158f2e88dd103c83b7a98c33961e196aba50e90f0c82f7c70251a86aea6b24fab5f8050a389521ab1fd483b0dd1022670e2d4155e669c367105a6be2d93c04452406060711cd4864c272ef1090a646fdf41484821806ddd7b69671b35ff55013c0bfc972f9e8701870a9540767c2574da1c100f3ea91efeff79348c092012227a3aa126e1912653f80736f394abfe7807bfaa0a79cee9d7eac5004d411497c7e99dcee181d3eb5f4659cab60383b65a1ebc6b95132480b5376b9ce05cdae0645003da532aed2f046a01aa1b774ce1b87c8ed9240621fdbee803c5da1e0264c2429a38532634b035754e3de00a82629f8058880bcefaf222ef0d90155c0772da57f6b10269c7a7484243af78d8a156d4900d428c6212b1976a4e6aec5d3055583e9fb2c0254626d187b3c02c7e005bb342b86c58e214c17340c71b6c363d975da48cd35098c85ee3c564702085e675b432917638201cbc229dadc816681f124033c9631c30c95d91c612ff5296413a6d43014739e4b82099779d803a19c919f66f90c41514d016ac7e6ad893679f8b174ef4d36288fc0751a85b40a9d81a804b23e5b4386a2b421e49003c0978ed4d1562d6316f009da889d9ea333c05223e985789233fd1c8e01b801c9adf13ac403e22b929e7cbe1b56ac126a806e00726b7c4eb0f064fc5f6a5129b05df80d51166558fe2cbcd8ee0d477089d22098a581c282d775546d339d30c02ba25fd5ad5c666009e862297448d510cf3dcf00ae897f56b571996e642f8586c68e5d67eac900d4a2d32b71155d885fe844b5eb627e10c0a111a2f4df3e41a803ba89bfc5fc8e1ea845003163db000497f4904426e1b034b3b00e1b98454aa9acedada92066157a143f04534e3b0a7bd43cb8b4dcd8e68e01dffa4a7a04a2c2f010c87486d249d98f99e00adcc7286765292e400d50e701110813554d4b8fae0122fafcc5d10ceb6e86572a055b9d183cfd8a06c5e80b8f4a6ad293e860f9c595d8f3d92028300079a93dbeb290c9d7ea0c02cf74256544e565d283036be8a294e0e67bfa1df05a57f35240cfb67f831b0694427e01c120d9c45d42efc2db07d5405e5c6a7aac48665e9f7b3375806792a2d11215300fb71f0a247956c7243db59068406a6f2453c020ceeb716f946422b00c56ce26fa04fc09304b1963925078d6b358a4d839abd7c4d00cc4315e4d482065f88a01cdd2fd3cd95ac50f403ce3424a2f26905cd16f62a80079d6af02cb0bbe1e5b82653b4c6641a1a89e065aa36531d6f0c3323491692e91164b06228187d2491c6f0aac074ef358579bc5c488602b4362bb08279ea75898ac628c9753e48172706031461e974330c0101b9cd53f94e74a4c9598ae01b436838f5b5f4b6e4bdceff6054e1e95f8c6a7804f16879f615acc812bd11bc56771ce5e180710a918308a58004d800068000480002800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7568549088) (instOfNatNat (nat_lit 7568549088))) (@OfNat.ofNat Nat (nat_lit 7568572608) (instOfNatNat (nat_lit 7568572608))) (@OfNat.ofNat Nat (nat_lit 4545700087022875201204691672761134639750386269170887774921561733457870669566206144356470361697279798964961464728434696797189619675812527385876140305918713832665455071868477555672350203086297620527869470480370311789162699653110538230911473924906754892925020864604343326669560360292439275612557779636590814715755464657272531286554592626952557529752152525403300616317872151843658435146846867689267045790788950241654142728233218168101064937934585901902637635167527581119394682693701399377430241837049114460265724850836634204944370225600570914697069310172006411387144787797828801337001278346924305587655643981073416056183782171267086445809137508337516723463629962167731758101134611105058365038947126466122048170309938534429861958249634339791790061364954263545231223781650987011088408356055844532564524343653243565449183621689252721658022705072235447107844095083786249292978976161580647345765575845149841016659455286404857007916509949189793280805263274796947289819956115759039636319581378413748379966213788180279018405744964635937780943233071113630639352113043586890541271330424825068725876588271983020417001229414896843896444091199544816958876561846561911734836779261482044025374657741439646035361049422101807649726193766367844756756825506079957850631693927942236739015115124837737343180585950742489899517476863885762154661059074011268637700000517381676477133598353568664567977795659335762117358694866311882976845091581634983097059401580257150230858865307194666326434534132223753605084749628876044533893449616333858332928950804305658312332459584442486837814922815158532055625069296719910603484585786151279198125749445123594213709385620069883783859873866806862387723093401469340201290543240724453141698422137980457005259919469933761602189066668715088093882894941576644502270631499422041571728453253985486032410762435393884057183874057665784153986809204551329830069596079688662706455658958332629985176002093590833388872770221668139975355962047138849958302620185004676960356385297152787509421586100236474259065536805282667445916310407894258798330660378601217071727162790663256856666701008701684675813411920231577095808295036120210775875546089645968200990635128109887164501206771206569551535358768653185681783725470281771545961196628188087899280924816815534640881793375928617920479095300134314194200046622750602772605569169927215761119777143312721618626585366339181834746348105658662464514388057065980309342958268887093084677967634337833929542934676859825989496665218661819769545356044149476743717135837789839314062340743160456129630552539487585891622264308136166337873877025805995073907695827780362357768498644925787505403497814959030149771919609537036710553840505490378578322687959510268844457070625980814908141076511752019890587330671359789060521185472362302779175594977430527411680045874903547780459457249486465883852935502550655477077795759875276747740218588207789567765715226709319514570247576701084332090127902955671068151383434095220451257219041836654139855219210733550721102794195810135362080469330919576733563532227657628006673573556259433276983233136622280710442246632066995797418176203647367208580725305999781947084691747587887991528224356652839835009016192930521434755486239007028523661324927128102507048273034243290422024792666058976872646371025717873416850174518645278005657072234408024605626375511584043832492571772716665089845814346901890446225393273649402790828039359716784217037284844024116645075896380055945084704560912417300280772235334435690925980419024573015420331033075098595721933440276276144456617248610540225815045123904338413381846845198433115402935867286568502159791756044435358590464555119072132139055707875651569520047937807056297262522685692249851467311434838923941593885908700301075848258754748731865275963059118129608585826338692314630813349904528380635916473976335828709772996640769) (instOfNatNat (nat_lit 4545700087022875201204691672761134639750386269170887774921561733457870669566206144356470361697279798964961464728434696797189619675812527385876140305918713832665455071868477555672350203086297620527869470480370311789162699653110538230911473924906754892925020864604343326669560360292439275612557779636590814715755464657272531286554592626952557529752152525403300616317872151843658435146846867689267045790788950241654142728233218168101064937934585901902637635167527581119394682693701399377430241837049114460265724850836634204944370225600570914697069310172006411387144787797828801337001278346924305587655643981073416056183782171267086445809137508337516723463629962167731758101134611105058365038947126466122048170309938534429861958249634339791790061364954263545231223781650987011088408356055844532564524343653243565449183621689252721658022705072235447107844095083786249292978976161580647345765575845149841016659455286404857007916509949189793280805263274796947289819956115759039636319581378413748379966213788180279018405744964635937780943233071113630639352113043586890541271330424825068725876588271983020417001229414896843896444091199544816958876561846561911734836779261482044025374657741439646035361049422101807649726193766367844756756825506079957850631693927942236739015115124837737343180585950742489899517476863885762154661059074011268637700000517381676477133598353568664567977795659335762117358694866311882976845091581634983097059401580257150230858865307194666326434534132223753605084749628876044533893449616333858332928950804305658312332459584442486837814922815158532055625069296719910603484585786151279198125749445123594213709385620069883783859873866806862387723093401469340201290543240724453141698422137980457005259919469933761602189066668715088093882894941576644502270631499422041571728453253985486032410762435393884057183874057665784153986809204551329830069596079688662706455658958332629985176002093590833388872770221668139975355962047138849958302620185004676960356385297152787509421586100236474259065536805282667445916310407894258798330660378601217071727162790663256856666701008701684675813411920231577095808295036120210775875546089645968200990635128109887164501206771206569551535358768653185681783725470281771545961196628188087899280924816815534640881793375928617920479095300134314194200046622750602772605569169927215761119777143312721618626585366339181834746348105658662464514388057065980309342958268887093084677967634337833929542934676859825989496665218661819769545356044149476743717135837789839314062340743160456129630552539487585891622264308136166337873877025805995073907695827780362357768498644925787505403497814959030149771919609537036710553840505490378578322687959510268844457070625980814908141076511752019890587330671359789060521185472362302779175594977430527411680045874903547780459457249486465883852935502550655477077795759875276747740218588207789567765715226709319514570247576701084332090127902955671068151383434095220451257219041836654139855219210733550721102794195810135362080469330919576733563532227657628006673573556259433276983233136622280710442246632066995797418176203647367208580725305999781947084691747587887991528224356652839835009016192930521434755486239007028523661324927128102507048273034243290422024792666058976872646371025717873416850174518645278005657072234408024605626375511584043832492571772716665089845814346901890446225393273649402790828039359716784217037284844024116645075896380055945084704560912417300280772235334435690925980419024573015420331033075098595721933440276276144456617248610540225815045123904338413381846845198433115402935867286568502159791756044435358590464555119072132139055707875651569520047937807056297262522685692249851467311434838923941593885908700301075848258754748731865275963059118129608585826338692314630813349904528380635916473976335828709772996640769)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece245_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece245_q852_oai
