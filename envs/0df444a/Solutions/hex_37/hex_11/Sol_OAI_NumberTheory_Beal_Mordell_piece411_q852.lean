-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece411_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:39:35.770418+00:00
-- url     : https://prove2.me/submissions/fd28d0bb-df0b-439a-9747-082b0f3ff727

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
private theorem piece411_q852_oai : Chunk 15351213380 15354789320 :=
  certify 0xf56199a328cc85e130407c57a78ab37afd9f7c7960707c29b95a416c52f40340415b59c44cbf76068e56b805945308bfc3039fd1d2b6a42900f3e59207aa72d3795fbdf976b8e015628e2d025f9055b62dd34eab155d91879884a9ce22d103999f81ab0a74469d615c748d0d61e6e6e71da53662710204a9c86b4b28a808d6b52c7e7e8f541d45b46bf576c0d7416469136a6d1c7f2341b8b06f2feedc0f2850758a7671ab162280ec85dd1f4762446ec0dab7135646e36327298e01b72ebe72b22081ef408002d7fff1800587ffefcc35b7f181e6bced04d96049aa8bae8d1c650ad70cb028131dac749ae0a50e065805b58abcd58ee85f675f2c0c250176065b1d6551319606005849a4c16e03141fcb01d8792aa9db796da80b9207a7d3b7eaa6eeadbcec7037d734edd4f907a116e3802bc116958588871afc076337c04f931b2004e2811e6150837aab1242bb1c0acb1d227482d48a5a18e03767040c19c7a851171405ab1f8ab13b3b8a27e281a0f1b7cb0c5174852c501c1d7d58e5c699c5df804d52aa9a7ca2f2fbc100fca615e8a0001a8f82050c03a05766322ec90403a30e1767642f62ef45e6801191a6e7bf7edf8f0dc900a491400f9190d777a009fb13f40c28eb86fec7025a4986564a109715f81a9a03e62cf84e220ecc903482eb11a2f9b62051c6a54dccf9f4b7016c8036adf69b4f4698a0540afb47b30e810eb430318573be1fd61aa2614f9a027af99ae9bcc361fd240db540d6abe7aba70add5c7b4e6c664cda4baf63b5bcd036a01aaab5895a4d6a181e372cdc9458d757641f73fc5d601fa6b4f94ea0090151fd838153c3fb3d3b400eb54022305135d305fda77c3bd786b5f7b25dfa3d63959ac070a37da698487b720da16a13d87d9e4dfbc883a356216407778c088cd45396dfaef6772e6577961f7040e46021e5e4b29695f58e061b07c657aedb2cbb005bf0275cdec3e6aa0a380a5d02fdc3b21196ec0d7216047e6d4de2a2081765ed32f5437d42ec0241569ac56ca6817601008ecfeef947748ca4700efac5031a7061ab832920653a41ab05a457cbbf0015d525cbb48105e6439201a2f2c48ade0e9babf00b1a29e4e9a09f717842581c42ce78fd83df33bd00e8414f81ae02a7fdf8079107e223d213d6563f2c0cd02ee9d222c7e4053c26800ec32d32ab0a6dbafc00da7f9cda88398bdf6f9607524c443c64a26abb0236e3cba804c9176af7f9a0358698d0e2fd3723f04045bbe5489427ea977e02877d4d62f978fc01859340103f6f154d81187744096062e42ce2fa781a26f40ce4c22bf3707979a1039606b1bc0817c176746f40800587ffee800598003b7fff87fff380003800018000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15351213380) (instOfNatNat (nat_lit 15351213380))) (@OfNat.ofNat Nat (nat_lit 15354789320) (instOfNatNat (nat_lit 15354789320))) (@OfNat.ofNat Nat (nat_lit 113963929603879911483139984892727286222060185992981759205939431673982068180605569820252750064527090630263031295732159961388909586583127590635218979127074750145584910455024956787649169390164416189378304870395418102428078499185563952274625426656137478338275703662870915450125282090501076602957793279584297183654882884140103291041660243790672169442897358634383057951079623626587895411835319369269400346849435168173968001536839883894176052435310155174559922073106961959482444915281507924687161393014126538158713094344764661982589396956058860873439593467374873828701232967524987823983783479735148281705347334589473386124765424186671699829399870452444547336118311411260882891659365209855913912616989596211451601901648134655480475764086250452781735120521005958332371934053272424474667235408756026438261558206961589892837072639518586820270966990208980219159354428740822480257683816523445940971894686161982274013671836596727618126777752106703676867042649779990871187681149998030397452787771864015977649401536681270786261786600585400240530228149709309387999949821339458730529981881436177389302570829504596375370658136065668770227536721179330886086342989090707105535235999744884608070377693504899578085224469186015172750539718084128056444522492943392405365804907844570436717989613862976771644707584143441070862600889939687798030041832369570355579835525225421324724726894847342518705870769147448257138026264579942532546710379568823142168927520961622241446753806064740394458712097996840893719951921450006971498142526497153869593241038983699827628332033280207111728439198014160136142734230291085405730351006032724761067727588937666793646061960493034210253624450995135896695445936849429046415188492423573786627056740429003408965813679402250189117374480044589849221038816102927930846627591983611104249230654531013976586754949057534327322051446916545456408909128956728122737105763194719428318828925324494809902435050839468543054218089821179064030954441626632550127658704185283860710676173164766488813255073663122904652442357543722961762336757469098304612010679448925942861417659302149306355960638179186087809577252750072158958521331627677173180205129303345693725175759023601602444709166563738718680945217141871099661426979983968153533116871105942640833536643825507875668351592163197638687436383828946454682454495198499842989059258828524865784241214876260414905646260955907620867) (instOfNatNat (nat_lit 113963929603879911483139984892727286222060185992981759205939431673982068180605569820252750064527090630263031295732159961388909586583127590635218979127074750145584910455024956787649169390164416189378304870395418102428078499185563952274625426656137478338275703662870915450125282090501076602957793279584297183654882884140103291041660243790672169442897358634383057951079623626587895411835319369269400346849435168173968001536839883894176052435310155174559922073106961959482444915281507924687161393014126538158713094344764661982589396956058860873439593467374873828701232967524987823983783479735148281705347334589473386124765424186671699829399870452444547336118311411260882891659365209855913912616989596211451601901648134655480475764086250452781735120521005958332371934053272424474667235408756026438261558206961589892837072639518586820270966990208980219159354428740822480257683816523445940971894686161982274013671836596727618126777752106703676867042649779990871187681149998030397452787771864015977649401536681270786261786600585400240530228149709309387999949821339458730529981881436177389302570829504596375370658136065668770227536721179330886086342989090707105535235999744884608070377693504899578085224469186015172750539718084128056444522492943392405365804907844570436717989613862976771644707584143441070862600889939687798030041832369570355579835525225421324724726894847342518705870769147448257138026264579942532546710379568823142168927520961622241446753806064740394458712097996840893719951921450006971498142526497153869593241038983699827628332033280207111728439198014160136142734230291085405730351006032724761067727588937666793646061960493034210253624450995135896695445936849429046415188492423573786627056740429003408965813679402250189117374480044589849221038816102927930846627591983611104249230654531013976586754949057534327322051446916545456408909128956728122737105763194719428318828925324494809902435050839468543054218089821179064030954441626632550127658704185283860710676173164766488813255073663122904652442357543722961762336757469098304612010679448925942861417659302149306355960638179186087809577252750072158958521331627677173180205129303345693725175759023601602444709166563738718680945217141871099661426979983968153533116871105942640833536643825507875668351592163197638687436383828946454682454495198499842989059258828524865784241214876260414905646260955907620867)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece411_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece411_q852_oai
