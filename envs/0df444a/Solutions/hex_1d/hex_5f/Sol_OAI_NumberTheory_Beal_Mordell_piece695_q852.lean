-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece695_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:49:30.383644+00:00
-- url     : https://prove2.me/submissions/f5e1f1e4-b2fc-444a-94db-4a9a1137ca3f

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
private theorem piece695_q852_oai : Chunk 41459867368 41502894117 :=
  certify 0xc3708031dd6bffb3846cb00e7a7785d9ba6d6c85592008e58a895cf5249b9ec7005ad09e971a813143f8a04000f400016e6101d1ce7cd01507ecb03922282d52576b989a692047670ddf5ec4c45642c703c9678db353bb51a4363804f1db4d14a28606f7c5025295aaa5ef28b68fc8a0166628c1ba8fdeec5b14083d94daccf04b285e080151743588f06cef4b0c08002180002e14aba7df1afe6ff60810004500005c5a502639e5707ece3c9006d02a96a47b19acf5e380226cc60fa472495552c9005914e0d5bce615b81a7e04fc5a2c64c084f1c0027a6faf2095caf58228018f054bc31003214f0c0a5694bf8c713c56e07c98461612ac3530e9fcb00f89d2daa62e12fd382040011c00016ce58c0c6b228db5ff72400415f1e611c73ed73de48032e07a0cfe942886fc03f6bb58a3ea376a860819fe3e8d0e86ebdaec08002480001c55e4b375280634faf8e04001240000e39b078e9edfe37604124015ae714af467e1697ae480489ae3a1788482b901f4f8e39a92625e35f8063db99a9925e860ec08002480001ce6b02eb253e3ff9fe1960037d956c789fde85f2c700f98422f5d3988617e18075afb19e293436ebf51c0da31403693e652e4e0818063be7a260a9ce130c0c679499927f1abe87e01c7121b1c828a0383040203c757871ee7b728a2807a7a45178a3196069872c0c281b9669cdfb8a5e08100049000027ffd85ca98613249ae72c080024800001d7de04a500222e778601c3eb83a84e31754727240bcf3357035cbb230ce28114ccac790575fedafc0ea2a8c5bc7758b6e00b7ff2250a13e83ef4024e76c4bbc499f56bda480416f4ca2d553a332fc037b16731364e0950202f1a600961d5d04f07a0b6ee0009200003fff6d1e6517a6137efa5811429c3e35488a7b02f1c0c55874de77233c6ef8602e600785124f27fbb03c077faaf2e0747b682060653379a8f3fc370200092000006fe4dbb02097200df808e6d88afd5ca902f50c0800247ffffee3eb1d060fe3ab14464804d644386c6bef0f5df1c0d52a3cbb03178134f9996069bb07c2583c9e8fd04015c2a440d82ae3376040011bffff9b7222b38f26f80bc8ccb013d74781fecc9656cfe380e2bfcab1167632a2731c09f3a51d36154770ff8606b4f520f1170eaf9dd1401bb07f22c217ee105860666818beea0c62e2904068c73ad6074257f76044c79579da25ceeab9b240800238000b8000c7fffd80002800008000c8000a (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 41459867368) (instOfNatNat (nat_lit 41459867368))) (@OfNat.ofNat Nat (nat_lit 41502894117) (instOfNatNat (nat_lit 41502894117))) (@OfNat.ofNat Nat (nat_lit 276096755734557076140337698693390230788409235925686489128855069644773778030864563727462470565455982175974396760227266864432355397469227716452538692420938011607429740984407481526619363464545757039893128118941762921669903345874616665288149074373208588714184653243511319597604528395538586689186877191963320500697449451484353039475561553991469303328734940905421862595488826669743714352044620108887919220309769700830535427744618013325171957564409744068708151729565501986926045247515304574192068815258291642081015471168097132866072760208902485895801820776319599961513521665977118685526786582224365743430008313006652326417925661840569754335736745344021066577321135420577378240523404646086360190592989635945736447870023707635978508030967136502902368116883926347508608771165001685014413592151688754343041338877259596017637282749883337696585301161825982252139746211924194301867660283187148763872910993796270685105626350471387980744443151597203489253280285963907511141678859085080654387704276430929525154080715377806196414149664234582408033865299062206319323440891262989769775760142638500928204232576296075192657638178659014193934917330103935183646213671063556782443115135394521366902908528684715877295723905287252291070387904082148557307679252295062493579221065296584279486504376525729519997009342319355787223243596631402322700440544007429490349586165298201124427470668021649969717209475928741008314797512754713296136778295891224551651185872691822919341538837312048783142648680657890397846375274524645125765563245545462619027979144193705954796238130542254440410848634145094228145233541390641557056775085178066560048550062453568855533078571401197998377561483050769114801816989336458009338637244266388544482902879734882356922034559613741057029430383044468623442102861522395751943126210942099499170745975682878755970871773229687994405002825589380887501644622653172660648017770515086121543675426715869190555815744750359072497113815901434103263890122501173866559016556041231840141815771202872530425567679724632256735790952251503754527928340919226456091603954638494287782111013538186527862395464891559723319436136828643915815279569748952174172186800013976842764025866) (instOfNatNat (nat_lit 276096755734557076140337698693390230788409235925686489128855069644773778030864563727462470565455982175974396760227266864432355397469227716452538692420938011607429740984407481526619363464545757039893128118941762921669903345874616665288149074373208588714184653243511319597604528395538586689186877191963320500697449451484353039475561553991469303328734940905421862595488826669743714352044620108887919220309769700830535427744618013325171957564409744068708151729565501986926045247515304574192068815258291642081015471168097132866072760208902485895801820776319599961513521665977118685526786582224365743430008313006652326417925661840569754335736745344021066577321135420577378240523404646086360190592989635945736447870023707635978508030967136502902368116883926347508608771165001685014413592151688754343041338877259596017637282749883337696585301161825982252139746211924194301867660283187148763872910993796270685105626350471387980744443151597203489253280285963907511141678859085080654387704276430929525154080715377806196414149664234582408033865299062206319323440891262989769775760142638500928204232576296075192657638178659014193934917330103935183646213671063556782443115135394521366902908528684715877295723905287252291070387904082148557307679252295062493579221065296584279486504376525729519997009342319355787223243596631402322700440544007429490349586165298201124427470668021649969717209475928741008314797512754713296136778295891224551651185872691822919341538837312048783142648680657890397846375274524645125765563245545462619027979144193705954796238130542254440410848634145094228145233541390641557056775085178066560048550062453568855533078571401197998377561483050769114801816989336458009338637244266388544482902879734882356922034559613741057029430383044468623442102861522395751943126210942099499170745975682878755970871773229687994405002825589380887501644622653172660648017770515086121543675426715869190555815744750359072497113815901434103263890122501173866559016556041231840141815771202872530425567679724632256735790952251503754527928340919226456091603954638494287782111013538186527862395464891559723319436136828643915815279569748952174172186800013976842764025866)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece695_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece695_q852_oai
