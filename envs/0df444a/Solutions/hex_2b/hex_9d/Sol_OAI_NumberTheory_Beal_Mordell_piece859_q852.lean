-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece859_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:55:10.391553+00:00
-- url     : https://prove2.me/submissions/1e276c17-23c6-4c88-9892-8c89e8353631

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
private theorem piece859_q852_oai : Chunk 69393827372 69541741064 :=
  certify 0x98af8048096ebc1dda72406a2e865f13f7c611de28017668e2d4d533fbde4501efd0897dc3199b85e8a040010c000840012400077f0500a6b6e3a7fe3040df8f850a0202b85c8015e1c75612695fcd0ab2c03e38eded77ab8c1ec2e480b144b7525d53fa99331c00ce0d50ed14991ae18648058d0738e4d578f6f231c047157a2ea37820bb7e011416d637072c3da63c700d9f1f8fcc2bc2f178202ba93fe2ab6e87f1b040506412357522cbdf6081000450001900041000145dd9d3ac57a732137172c0f0d6701010c8d797600215ab1fd6bca7976ab240d93759c2d6417f2f6081b933eb253252b97435c90373b1f821ad2d7a1e98a0382b97b43d6bd97f17c7010381dfd7638b1783f8a00eb2b11af7d4ac871c30090c1031caea9955668a04000f400044000e40002da6658ab05801b696b6cb035c741a3e255f24f7e1806d2791c8729bfc17e3f2c02b5e857a1f66d6f0e0819bd8a717a1367b28a6c900e8e4cf8dc230f3038204000d40001c000c4000091a4869b81e1d452e3c7023c05963c8a3ba50798e5806f89699e77b1b557dfc901ca163c8344b699c138a032c1ee9c1c5a92c9b7c70124d66430018dc5720249acc860031b8ae404935990c0063715c806c1d4c42e5097c34691c0fa8ca1cd8b16246ca0810002cfffff00028ffffb98163504679ebe0085c9010ecd0c95302e36b182018eafafd8aaa720dc832403c2e6f7fb809ca9e243960020e4560c77a0d64dc3005a4fb8999ffb83a1de38197dbc89a03324a40c100880a134687ae7edd806c9f03e258a6f156c10200049fffee00041fffe0cd695af7b13590d1c799a066dad52b331abc751d8934011dca78208175ab253e48012bf018b6b1252a84c5009f7340c8cda6ee28d638013c56388df97fa24fc50305aa79a07f8f5405e1810001efffed0001afffe93f2c45cb6f776b6953c90207aeea2554f4a7aded9201f70990ef1760f4c39c7028101df9f7bedeb36f8a0400063fff940005bfff830250deeb68e3eb82672403f1869dcb0dcf300fd79601b9c5d9fdc83424baf8cb020002dfffba0003dffff60009a0007541807c8133b3f1c8a8c5fa4902000a60006e000a600064032b997ae79a86aa8206ed4e27d12a87e40a9140506040014c000b9f01724d5f1f791bb34cb00b31975ed7627d91358a0400144000ac0013c00098596f2d18485495d24c700ac32517f7c7ae697e1810004d0002264d4b1fb9a9148ff824901aadcca42509fdcdb1b92066d8320fc13f2f07d040800258001d800158000c8000e8000b8001380011 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 69393827372) (instOfNatNat (nat_lit 69393827372))) (@OfNat.ofNat Nat (nat_lit 69541741064) (instOfNatNat (nat_lit 69541741064))) (@OfNat.ofNat Nat (nat_lit 27461592339183452804775938717394583686787195843169486728719658469044084517619038233774956307450265064592075135730842370656683234508809995732624078035034553017846504544330215915452623947999024861339617778282260449230727476294727543627786841141738004091162747689274720440114800558037093814240267875857823533035197990066485263882572130383465215125434727558365357237739077583495089021804683478963918082506676905299203673155177285175344282661530683802374271307373992915414225394204314883057810523380682814715889776072568013608699011750492321568808311277109533335378365640517649651678250789597882222678448967144228997136420854599666169260600142782775982114724172996383328998826157218362366337878338645984609483770478887048084963009130811204749200393099970898309278921221687176125936509300229454599387520895544000414225321443789303029787036033792749545530583396920519520666220907851167402053522382188064117933470270080935131889321166557820194790347323006278832971977527716234819001849699256715599450229359406922768005338164148781829776681094721505516552697675356852116225076522927478257387371209808139500755538117276482193947543857118352190598665540077853552444506828716155429835359871237136584191122649226701233054317557695966681302699915166485016025545082124179396740622781140847443954760326156785256983394805231515202681338911391407571164236439182391246950943095131549527069558150466535782792879591021326245666567968062789067599902637505142881175253860083618586745420182304873183220889905652302446705866698035672855709141075344257884552771555231009394385318103921941755418762266324287335444872234134142330672989736320114029291429644872743100008307292783154014430079702803580147975671879436168575737559847805085446767464443991957345895495226322875418614855638616515132968571866173963919372652077895154027492759059054377874816298713904307466617858058255658232678072518442316696482781957129120838453492494742633123367468144019391554765044021060982321121440356622666269650038412788884070753896695652058162285524145486649495942786282291637543954285926607580895917730572393109250352645847336997383750733437095289702915491404045577110711200071043046291075071780885805492910165190725756582370943835119599747908997623798759986798834469788916420137451537) (instOfNatNat (nat_lit 27461592339183452804775938717394583686787195843169486728719658469044084517619038233774956307450265064592075135730842370656683234508809995732624078035034553017846504544330215915452623947999024861339617778282260449230727476294727543627786841141738004091162747689274720440114800558037093814240267875857823533035197990066485263882572130383465215125434727558365357237739077583495089021804683478963918082506676905299203673155177285175344282661530683802374271307373992915414225394204314883057810523380682814715889776072568013608699011750492321568808311277109533335378365640517649651678250789597882222678448967144228997136420854599666169260600142782775982114724172996383328998826157218362366337878338645984609483770478887048084963009130811204749200393099970898309278921221687176125936509300229454599387520895544000414225321443789303029787036033792749545530583396920519520666220907851167402053522382188064117933470270080935131889321166557820194790347323006278832971977527716234819001849699256715599450229359406922768005338164148781829776681094721505516552697675356852116225076522927478257387371209808139500755538117276482193947543857118352190598665540077853552444506828716155429835359871237136584191122649226701233054317557695966681302699915166485016025545082124179396740622781140847443954760326156785256983394805231515202681338911391407571164236439182391246950943095131549527069558150466535782792879591021326245666567968062789067599902637505142881175253860083618586745420182304873183220889905652302446705866698035672855709141075344257884552771555231009394385318103921941755418762266324287335444872234134142330672989736320114029291429644872743100008307292783154014430079702803580147975671879436168575737559847805085446767464443991957345895495226322875418614855638616515132968571866173963919372652077895154027492759059054377874816298713904307466617858058255658232678072518442316696482781957129120838453492494742633123367468144019391554765044021060982321121440356622666269650038412788884070753896695652058162285524145486649495942786282291637543954285926607580895917730572393109250352645847336997383750733437095289702915491404045577110711200071043046291075071780885805492910165190725756582370943835119599747908997623798759986798834469788916420137451537)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece859_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece859_q852_oai
