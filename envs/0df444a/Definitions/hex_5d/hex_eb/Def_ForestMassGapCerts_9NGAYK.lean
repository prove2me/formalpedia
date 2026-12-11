-- Prove2me | Definitions.hex_5d.hex_eb.Def_ForestMassGapCerts_9NGAYK
-- name    : ForestMassGapCerts_9NGAYK
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T11:42:18.062675+00:00
-- url     : https://prove2.me/theorems/5deb0fe5-1361-5780-9080-2281cac2f6e0
-- title:
--   Core Lean 4 Definitions for Extremal Forward-Forest Gauge Fixing, Bakry-Emery-Weingarten Wasserstein Contraction, and Strong-Coupling Mass-Gap Thres
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Extremal Forward-Forest Gauge Fixing, Bakry-Emery-Weingarten Wasserstein Contraction, and Strong-Coupling Mass-Gap Thresholds for d-Dimensional SU(N) Wilson Lattice Yang-Mills Theory** (`ARR-2026-641N51J0VR9NGAYK`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/ForestMassGapCerts.lean` ([AIRR.SCIENCE record `ARR-2026-641N51J0VR9NGAYK`](https://airr.science/papers/ARR-2026-641N51J0VR9NGAYK/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Extremal Forward-Forest Gauge Fixing, Bakry-Emery-Weingarten Wasserstein Contraction, and Strong-Coupling Mass-Gap Thresholds for d-Dimensional SU(N) Wilson Lat", AIRR.SCIENCE record ARR-2026-641N51J0VR9NGAYK, https://airr.science/papers/ARR-2026-641N51J0VR9NGAYK/ (DOI: 10.5281/zenodo.24644538) — src/lean/ForestMassGapCerts.lean (definitions)

/-!
ForestMassGapCerts.lean — Standalone zero-import, zero-sorry, zero-Classical.choice
Lean 4.36.0 mechanical verification kernel for Paper YM-2:
  "Extremal Forward-Forest Gauge Fixing, Bakry-Emery-Weingarten Wasserstein
   Contraction, and Strong-Coupling Mass-Gap Thresholds for d-Dimensional SU(N)
   Wilson Lattice Yang-Mills Theory"

Mechanically verified theorems (pure Lean 4 core, no Mathlib, no sorry, no Classical.choice):
  1. 3D mod-3 balanced forward forest on (Z/3Z)^3:
       - All 81 plaquettes satisfy f_p in {1, 2} (exact counts: 54 with f_p=1, 27 with f_p=2).
       - All 54 active links have uniform active-partner degree exactly 7.
  2. 4D mod-2 straight-line forest on (Z/2Z)^4 & universal d >= 4 parity lift:
       - Straight-line property, f_p = 1 on all 96 plaquettes, uniform active degree 12 on all 48 active links.
       - Parity-lift collision freedom table4(x ^^^ 3) != table4(x) on all 16 residues,
         certifying f_p in {0, 1}, average active degree 6d-12, and max active degree 6d-10 for all d >= 4.
  3. Exact d-dimensional (2d-1)-spin even-vertex star contraction & dimensional crossover:
       - d = 3 crossover: mod-3 forest 1/7 strictly beats 3D even-star c*_star(3) = (sqrt(17)-3)/8.
       - Universal d >= 4 crossover: for ALL d >= 4, even-star strictly beats 1/(6d-12).
  4. Universal all-N 't Hooft N^2-scaling law in 4D:
       - For EVERY N >= 2 and beta / N^2 <= 2925/100000, pure Bakry-Emery 7-spin star contracts.
  5. Exact rational verification of ALL 18 strong-coupling mass-gap certificates
     (3D/4D/5D/6D SU(2), SU(3) BE & Weingarten-Russo-Dye with exact rational Weyl moments m=0..16
      and geometric remainder bound, and 4D SU(4)/SU(5)/SU(6)).
-/

namespace ForestMassGapCerts

/-! ## 1. 3D Mod-3 Balanced Forward Forest on (Z/3Z)^3 -/

def sig3 (x y z : Nat) : Nat := (3 - (x + y + z) % 3) % 3

def step3 (x y z mu : Nat) : Nat × Nat × Nat :=
  match mu with
  | 0 => ((x + 1) % 3, y, z)
  | 1 => (x, (y + 1) % 3, z)
  | _ => (x, y, (z + 1) % 3)

def back3 (x y z mu : Nat) : Nat × Nat × Nat :=
  match mu with
  | 0 => ((x + 2) % 3, y, z)
  | 1 => (x, (y + 2) % 3, z)
  | _ => (x, y, (z + 2) % 3)

def isFix3 (x y z mu : Nat) : Nat := if sig3 x y z == mu then 1 else 0
def isAct3 (x y z mu : Nat) : Nat := if sig3 x y z != mu then 1 else 0

def plaqFix3 (x y z mu nu : Nat) : Nat :=
  let (x1, y1, z1) := step3 x y z mu
  let (x2, y2, z2) := step3 x y z nu
  isFix3 x y z mu + isFix3 x1 y1 z1 nu + isFix3 x2 y2 z2 mu + isFix3 x y z nu

def activeDeg3 (x y z mu : Nat) : Nat :=
  let contrib (nu : Nat) : Nat :=
    if nu == mu then 0
    else
      let (x1, y1, z1) := step3 x y z mu
      let (x2, y2, z2) := step3 x y z nu
      let fwd := isAct3 x1 y1 z1 nu + isAct3 x2 y2 z2 mu + isAct3 x y z nu
      let (bx, by_, bz) := back3 x y z nu
      let (bx1, by1, bz1) := step3 bx by_ bz mu
      let bwd := isAct3 bx by_ bz nu + isAct3 bx1 by1 bz1 nu + isAct3 bx by_ bz mu
      fwd + bwd
  contrib 0 + contrib 1 + contrib 2

def allD3PlaquettesBalanced : Bool :=
  (List.range 3).all fun x =>
    (List.range 3).all fun y =>
      (List.range 3).all fun z =>
        let f01 := plaqFix3 x y z 0 1
        let f02 := plaqFix3 x y z 0 2
        let f12 := plaqFix3 x y z 1 2
        (f01 == 1 || f01 == 2) && (f02 == 1 || f02 == 2) && (f12 == 1 || f12 == 2)

def countD3PlaquettesWithF (target : Nat) : Nat :=
  (List.range 3).foldl (fun acc x =>
    acc + (List.range 3).foldl (fun acc2 y =>
      acc2 + (List.range 3).foldl (fun acc3 z =>
        let c01 := if plaqFix3 x y z 0 1 == target then 1 else 0
        let c02 := if plaqFix3 x y z 0 2 == target then 1 else 0
        let c12 := if plaqFix3 x y z 1 2 == target then 1 else 0
        acc3 + c01 + c02 + c12) 0) 0) 0

def allD3ActiveLinksDeg7 : Bool :=
  (List.range 3).all fun x =>
    (List.range 3).all fun y =>
      (List.range 3).all fun z =>
        (List.range 3).all fun mu =>
          (sig3 x y z == mu) || (activeDeg3 x y z mu == 7)

def countD3ActiveLinks : Nat :=
  (List.range 3).foldl (fun acc x =>
    acc + (List.range 3).foldl (fun acc2 y =>
      acc2 + (List.range 3).foldl (fun acc3 z =>
        acc3 + (List.range 3).foldl (fun acc4 mu =>
          acc4 + isAct3 x y z mu) 0) 0) 0) 0

/-! ## 2. 4D Mod-2 Straight-Line Forest & Universal d >= 4 Parity Lift -/

def table4 (x : Nat) : Nat :=
  match x % 16 with
  | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 3
  | 4 => 3 | 5 => 1 | 6 => 2 | 7 => 1
  | 8 => 1 | 9 => 2 | 10 => 1 | 11 => 3
  | 12 => 3 | 13 => 2 | 14 => 0 | _ => 0

def flip4 (x mu : Nat) : Nat := x ^^^ (1 <<< mu)
def isFix4 (x mu : Nat) : Nat := if table4 x == mu then 1 else 0
def isAct4 (x mu : Nat) : Nat := if table4 x != mu then 1 else 0

def plaqFix4 (x mu nu : Nat) : Nat :=
  isFix4 x mu + isFix4 (flip4 x mu) nu + isFix4 (flip4 x nu) mu + isFix4 x nu

def activeDeg4 (x mu : Nat) : Nat :=
  (List.range 4).foldl (fun acc nu =>
    if nu == mu then acc
    else
      let fwd := isAct4 (flip4 x mu) nu + isAct4 (flip4 x nu) mu + isAct4 x nu
      let y := flip4 x nu
      let bwd := isAct4 y nu + isAct4 (flip4 y mu) nu + isAct4 y mu
      acc + fwd + bwd) 0

def allD4StraightLine : Bool :=
  (List.range 16).all fun x => table4 (flip4 x (table4 x)) == table4 x

def allD4PlaquettesF1 : Bool :=
  (List.range 16).all fun x =>
    (List.range 4).all fun mu =>
      (List.range 4).all fun nu =>
        (nu <= mu) || (plaqFix4 x mu nu == 1)

def allD4ActiveLinksDeg12 : Bool :=
  (List.range 16).all fun x =>
    (List.range 4).all fun mu =>
      (table4 x == mu) || (activeDeg4 x mu == 12)

def allDGe4ParityLiftValid : Bool :=
  (List.range 16).all fun x => table4 (x ^^^ 3) != table4 x

/-! ## 3. Exact Rational Arithmetic & Even-Vertex Star Contraction Criterion -/

/-- Exact rational contraction condition lambda_d(p/q) < 1 for the d-dimensional (2d-1)-spin star:
    lambda_d(c) = 2(d-1)c(1+c) / (1 - 2(d-2)c - 2(d-1)c^2) < 1
    iff both 1 - 2(d-2)c - 2(d-1)c^2 > 0 and (4d-6)c + 4(d-1)c^2 < 1.
    Note: the second inequality automatically implies the first since 4d-6 >= 2(d-2) and 4(d-1) >= 2(d-1). -/
def starContracts (d p q : Nat) : Prop :=
  (4 * d - 6) * p * q + 4 * (d - 1) * p * p < q * q

/-! ## 4. Universal All-N 't Hooft N^2-Scaling Law in 4D -/

/-! ## 5. Exact Rational Verification of SU(2) Sharp-Quarter Certificates (5 cases) -/

-- c = beta_W / 4

/-! ## 6. Exact Rational Verification of Pure Bakry-Emery SU(N) Certificates (8 cases) -/

-- For beta = bp/bq, K_BE = N/2 - 2(d-1)*bp/(N*bq) = (N^2*bq - 4(d-1)*bp)/(2*N*bq)
-- Hence c_BE = (bp/(N*bq)) / K_BE = (2*bp) / (N^2*bq - 4(d-1)*bp).
def cBE_num (bp : Nat) : Nat := 2 * bp
def cBE_den (N d bp bq : Nat) : Nat := N * N * bq - 4 * (d - 1) * bp

/-! ## 7. Exact Rational & Directed-Rounding SU(3) Weyl-Moment Russo-Dye + Weingarten Certificates (5 cases) -/

/-- Ceiling division ceil(a / d) in Nat, with machine-checked upper-bound soundness. -/
def ceilDiv (a d : Nat) : Nat := (a + d - 1) / d

def fact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Exact SU(3) Haar moments E[(Re Tr U)^m] = (num, den) for m = 0..16, certified by constant-term extraction. -/
def su3Moments : List (Nat × Nat) := [
  (1, 1), (0, 1), (1, 2), (1, 4),
  (3, 4), (15, 16), (65, 32), (231, 64),
  (973, 128), (1995, 128), (4347, 128), (4785, 64),
  (86757, 512), (1597167, 4096), (7485621, 8192), (35566531, 16384),
  (171250365, 32768)
]

/-- Directed-rounding fixed-point upper bound on Z_{SU(3)}(tp/tq) scaled by S = 10^9:
    Each term m = 0..16 is rounded UP via ceilDiv, plus the geometric tail (3t)^17 / (17! * (1 - 3t/18))
    rounded UP via ceilDiv. By ceilDiv_sound, S * Z_{SU(3)}(t) <= Zsu3ScaledUp tp tq. -/
def scaleZ : Nat := 1000000000

def Zsu3ScaledUp (tp tq : Nat) : Nat :=
  let partialUp := (su3Moments.zip (List.range 17)).foldl (fun acc ((mn, md), m) =>
    acc + ceilDiv (scaleZ * mn * (tp ^ m)) (md * (tq ^ m) * fact m)) 0
  -- tail = (3*tp)^17 * (18*tq) / (tq^17 * 17! * (18*tq - 3*tp))
  let tailUp := ceilDiv (scaleZ * ((3 * tp) ^ 17) * (18 * tq))
                        ((tq ^ 17) * fact 17 * (18 * tq - 3 * tp))
  partialUp + tailUp

/-- Check all four exact rational/directed-rounding links of a Bakry-Emery-Weingarten SU(3) certificate:
    (1) 3t < 18 (geometric tail valid) and Zsu3ScaledUp(t) / scaleZ <= zNum / zDen
    (2) (G_hi - 1/2)^2 >= (5/192) * (Z_hi - 1)  (eliminating sqrt in Weingarten bound)
    (3) c_hi^2 * K_BE^2 >= (beta/3)^2 * G_hi     (eliminating sqrt in c_BEW)
    (4) Contraction theta(c_hi) < 1 (either 7*c_hi < 1, 12*c_hi < 1, or starContracts d). -/
def checkBEW (d bp bq zNum zDen gNum gDen cNum cDen : Nat) (isStar : Bool) (forestDeg : Nat) : Bool :=
  let tp := 4 * (d - 1) * bp
  let tq := 3 * bq
  let tailOk := 3 * tp < 18 * tq
  let zOk := Zsu3ScaledUp tp tq * zDen <= zNum * scaleZ
  let gOk := (2 * gNum > gDen) && (zNum > zDen) &&
             ((2 * gNum - gDen) * (2 * gNum - gDen) * 192 * zDen >=
              20 * gDen * gDen * (zNum - zDen))
  let kPos := 4 * (d - 1) * bp < 9 * bq
  let kDen := cBE_den 3 d bp bq
  let kNum := cBE_num bp
  let cOk := cNum * cNum * kDen * kDen * gDen >= cDen * cDen * kNum * kNum * gNum
  let contractOk :=
    if isStar then
      (4 * d - 6) * cNum * cDen + 4 * (d - 1) * cNum * cNum < cDen * cDen
    else
      forestDeg * cNum < cDen
  tailOk && zOk && gOk && kPos && cOk && contractOk

/-! ## Axiom Audit (zero sorry, zero Classical.choice) -/

end ForestMassGapCerts


