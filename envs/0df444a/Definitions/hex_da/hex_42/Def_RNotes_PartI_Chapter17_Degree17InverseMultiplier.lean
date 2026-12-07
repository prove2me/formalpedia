-- Prove2me | Definitions.hex_da.hex_42.Def_RNotes_PartI_Chapter17_Degree17InverseMultiplier
-- name    : RNotes_PartI_Chapter17_Degree17InverseMultiplier
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T14:41:44.319482+00:00
-- url     : https://prove2.me/theorems/da42e2ec-804c-5010-8f39-9aeb76f418ed
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Degree17InverseMultiplier
-- statement:
--   Support module `RNotes.PartI.Chapter17.Degree17InverseMultiplier` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 49 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Degree17InverseMultiplier of the rnote repository at 1c2af71d.

import Definitions.hex_e3.hex_9b.Def_RNotes_PartI_Chapter15_Entry_15_9_1_Series
import Definitions.hex_f5.hex_f2.Def_RNotes_PartI_Chapter02_Euler251Products

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Seven positive eta products of weight 12 at level 68 prove the
inverse degree-seventeen multiplier identity. The common initial
power of the nome is 25; the existing length-97 integer certificate
therefore covers the entire Sturm test. -/
namespace RNotes.PartI.Chapter17.Degree17InverseMultiplier

open RNotes Complex Filter
open RNotes.PartIII.Chapter06
open RNotes.PartIII.Chapter06.EtaQuotientModularity
open RNotes.PartIII.Chapter06.Entry_6_4_3_Period
open RNotes.PartI.Chapter15.Entry1591Series
  (ep epD epN Realizes realizes_X realizes_mul realizes_pow realizes_epD
    cutoff count Agrees agrees_refl agrees_mul agrees_pow epD_agrees
    Rep RepC read seed96 seed96_rep block96 block96_rep)
open RNotes.PartI.Chapter02 (qPochR qPochR_pos)
open UpperHalfPlane hiding I
open scoped Topology BigOperators ModularForm MatrixGroups Manifold

noncomputable section

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000

private def extraExp (d : ℕ) : ℕ :=
  if d = 1 then 2 else
  if d = 2 then 0 else
  if d = 4 then 0 else
  if d = 17 then 2 else
  if d = 34 then 2 else
  if d = 68 then 4 else
  0

private def baseExp (i : Fin 7) (d : ℕ) : ℕ :=
  if d = 1 then (match i.val with
    | 0 => 0
    | 1 => 2
    | 2 => 4
    | 3 => 1
    | 4 => 2
    | 5 => 3
    | 6 => 2
    | _ => 0) else
  if d = 2 then (match i.val with
    | 0 => 6
    | 1 => 6
    | 2 => 0
    | 3 => 6
    | 4 => 3
    | 5 => 3
    | 6 => 2
    | _ => 0) else
  if d = 4 then (match i.val with
    | 0 => 2
    | 1 => 0
    | 2 => 4
    | 3 => 1
    | 4 => 3
    | 5 => 2
    | 6 => 2
    | _ => 0) else
  if d = 17 then (match i.val with
    | 0 => 4
    | 1 => 2
    | 2 => 0
    | 3 => 3
    | 4 => 2
    | 5 => 1
    | 6 => 2
    | _ => 0) else
  if d = 34 then (match i.val with
    | 0 => 0
    | 1 => 0
    | 2 => 6
    | 3 => 0
    | 4 => 3
    | 5 => 3
    | 6 => 4
    | _ => 0) else
  if d = 68 then (match i.val with
    | 0 => 2
    | 1 => 4
    | 2 => 0
    | 3 => 3
    | 4 => 1
    | 5 => 2
    | 6 => 2
    | _ => 0) else
  0

private def rowShift (i : Fin 7) : ℕ :=
  match i.val with
  | 0 => 0
  | 1 => 4
  | 2 => 0
  | 3 => 2
  | 4 => 0
  | 5 => 2
  | 6 => 4
  | _ => 0

private def fullExp (i : Fin 7) (d : ℕ) : ℕ :=
  baseExp i d + extraExp d

private def er (i : Fin 7) (d : ℕ) : ℤ := (fullExp i d : ℤ)

private theorem div68 : (68:ℕ).divisors = {1,2,4,17,34,68} := by
  decide +kernel

private theorem criterion (i : Fin 7) : EtaQuotientCriterion 68 (er i) 12 := by
  refine ⟨by decide,by decide,?_,⟨6,by norm_num⟩,?_,?_,?_,?_⟩
  · rw [etaQuotientWeight_eq_iff,div68]
    fin_cases i <;> decide +kernel
  · rw [etaInfinityNumerator,div68]
    fin_cases i <;> decide +kernel
  · rw [etaZeroNumerator,div68]
    fin_cases i <;> decide +kernel
  · refine ⟨(![1680747204608,1680747204608,1680747204608,1680747204608,1680747204608,1680747204608,28572702478336] i : ℚ),?_⟩
    fin_cases i <;> norm_num [etaCharacterArgument,div68,er,fullExp,baseExp,
      extraExp,Finset.prod_insert,_root_.zpow_natCast,zpow_ofNat] <;> decide +kernel
  · intro c hc
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro d hd
    unfold er
    positivity

private abbrev MF := ModularForm (Gamma0Real 68) 12

private def form (i : Fin 7) : MF :=
  (etaQuotientModularCriterion 68 (er i) 12 (criterion i)).choose

private theorem form_eq (i : Fin 7) (τ : ℍ) :
    form i τ = etaQuotient 68 (er i) (τ:ℂ) :=
  (etaQuotientModularCriterion 68 (er i) 12 (criterion i)).choose_spec τ

private def qp (z : ℂ) : ℂ := Function.Periodic.qParam 1 z

private lemma qp_exp (z : ℂ) : qp z = Complex.exp (2*(Real.pi:ℂ)*I*z) := by
  simp [qp,Function.Periodic.qParam]

private lemma qp_norm (z : ℍ) : ‖qp (z:ℂ)‖ < 1 :=
  Function.Periodic.norm_qParam_lt_one (by norm_num) z.im_pos

private lemma qp_scale (d : ℕ) (z : ℂ) : qp ((d:ℂ)*z)=qp z^d := by
  rw [qp_exp,qp_exp,← Complex.exp_nsmul]
  congr 1
  simp [nsmul_eq_mul] <;> ring

private def phase (z : ℂ) : ℂ := Complex.exp ((Real.pi:ℂ)*I*z/12)

private lemma phase24 (z : ℂ) : phase z^24=qp z := by
  rw [qp_exp]
  unfold phase
  rw [← Complex.exp_nsmul]
  congr 1
  norm_num [nsmul_eq_mul] <;> ring

private lemma eta_scale (d : ℕ) (z : ℂ) :
    ModularForm.eta ((d:ℂ)*z)=phase z^d*eulerDisk643 (qp z^d) := by
  have hp : Complex.exp ((Real.pi:ℂ)*I*((d:ℂ)*z)/12)=phase z^d := by
    unfold phase
    rw [← Complex.exp_nsmul]
    congr 1
    simp [nsmul_eq_mul] <;> ring
  have hq : EtaProductPhase.q ((d:ℂ)*z)=qp z^d := by
    rw [← qp_scale]
    simp [EtaProductPhase.q,qp_exp]
  rw [EtaSTTransform.eta_eq_etaProduct,EtaProductPhase.etaProduct,hp,hq]
  rfl

private def rowValue (q : ℂ) (s : ℕ) (r : ℕ → ℕ) : ℂ :=
  q^s *
    eulerDisk643 (q^1)^(r 1) *
    eulerDisk643 (q^2)^(r 2) *
    eulerDisk643 (q^4)^(r 4) *
    eulerDisk643 (q^17)^(r 17) *
    eulerDisk643 (q^34)^(r 34) *
    eulerDisk643 (q^68)^(r 68)

private theorem form_apply (i : Fin 7) (τ : ℍ) :
    form i τ = rowValue (qp (τ:ℂ)) 25 extraExp *
      rowValue (qp (τ:ℂ)) (rowShift i) (baseExp i) := by
  rw [form_eq]
  unfold etaQuotient rowValue
  rw [div68]
  fin_cases i <;> norm_num [er,fullExp,baseExp,extraExp,rowShift,Finset.prod_insert,
    _root_.zpow_natCast,zpow_ofNat,eta_scale,← phase24] <;> ring

private def rowSeries (R : Type*) [CommRing R] (s : ℕ) (r : ℕ → ℕ) : PowerSeries R :=
  PowerSeries.X^s *
    (epD R 1 (by decide))^(r 1) *
    (epD R 2 (by decide))^(r 2) *
    (epD R 4 (by decide))^(r 4) *
    (epD R 17 (by decide))^(r 17) *
    (epD R 34 (by decide))^(r 34) *
    (epD R 68 (by decide))^(r 68)

private def finiteSeries (s : ℕ) (r : ℕ → ℕ) : PowerSeries ℤ :=
  PowerSeries.X^s *
    (epN ℤ 1 (count 1))^(r 1) *
    (epN ℤ 2 (count 2))^(r 2) *
    (epN ℤ 4 (count 4))^(r 4) *
    (epN ℤ 17 (count 17))^(r 17) *
    (epN ℤ 34 (count 34))^(r 34) *
    (epN ℤ 68 (count 68))^(r 68)

private theorem series_agrees (s : ℕ) (r : ℕ → ℕ) :
    Agrees (rowSeries ℤ s r) (finiteSeries s r) := by
  unfold rowSeries finiteSeries
  exact agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_refl _) (agrees_pow (epD_agrees 1 (by decide)) _)) (agrees_pow (epD_agrees 2 (by decide)) _)) (agrees_pow (epD_agrees 4 (by decide)) _)) (agrees_pow (epD_agrees 17 (by decide)) _)) (agrees_pow (epD_agrees 34 (by decide)) _)) (agrees_pow (epD_agrees 68 (by decide)) _)

private def vecFor (s : ℕ) (r : ℕ → ℕ) : List ℤ :=
  block96 68 (r 68) (count 68) (block96 34 (r 34) (count 34) (block96 17 (r 17) (count 17) (block96 4 (r 4) (count 4) (block96 2 (r 2) (count 2) (block96 1 (r 1) (count 1) (seed96 s))))))

private theorem vecFor_rep (s : ℕ) (r : ℕ → ℕ) :
    Rep (vecFor s r) (finiteSeries s r) := by
  unfold vecFor finiteSeries
  exact block96_rep _ _ _ _ _ (block96_rep _ _ _ _ _ (block96_rep _ _ _ _ _ (block96_rep _ _ _ _ _ (block96_rep _ _ _ _ _ (block96_rep _ _ _ _ _ (seed96_rep _))))))

private theorem series_map (s : ℕ) (r : ℕ → ℕ) :
    PowerSeries.map (Int.castRingHom ℂ) (rowSeries ℤ s r) = rowSeries ℂ s r := by
  simp [rowSeries,epD,ep,PowerSeries.map_expand,
    RNotesQseries.PartIV.Ch19.map_qPochInfPS]

private theorem vecFor_repC (s : ℕ) (r : ℕ → ℕ) :
    RepC (vecFor s r) (rowSeries ℂ s r) := by
  intro n hn
  have h := vecFor_rep s r n hn
  have h' : RNotes.PartI.Chapter15.Entry1591Series.read (vecFor s r) n = (finiteSeries s r).coeff n := by
    unfold RNotes.PartI.Chapter15.Entry1591Series.read
    rw [h] <;> rfl
  rw [← series_map,PowerSeries.coeff_map,series_agrees s r n hn,h'] <;> rfl

private def vecData (i : Fin 7) : List ℤ :=
  match i.val with
  | 0 => [1, 0, -6, 0, 7, 0, 22, 0, -49, 0, -14, 0, 64, 0, 20, 0, 27, -4, -140, 24, -42, -28, 42, -88, 21, 196, 384, 56, -183, -256, -266, -80, 7, -108, -126, 560, 72, 168, -70, -168, 533, -84, 134, -1536, -169, 732, -40, 1064, -185, -28, -492, 520, -553, -384, 812, 392, -364, -1780, 734, -1320, 1398, 452, -464, 1184, -847, 1060, -980, 2400, 633, -28, -288, -3920, -985, 2128, 250, -2600, 948, 552, 712, -1072, 798, -868, -78, 4032, -2094, -4604, 608, 2640, 1778, 2428,
      -1524, 6296, 278, 1096, -1862, -4768, -259]
  | 1 => [0, 0, 0, 0, 1, -2, -7, 14, 16, -28, -7, -14, -21, 96, 35, -28, -63, -98, 83, -96, 23, 194, -61, 238, 0, -298, -217, -26, 252, -114, -80, -14, 202, 254, 397, 72, -384, 52, -729, -414, -530, 282, 887, 408, 556, -602, 963, -530, -499, 450, -389, -108, -1343, 0, -760, 982, 1734, 558, -1600, 228, 2131, -1682, 616, -1370, 521, 242, -1049, -196, -1370, 1706, 1536, 680, -990, -516, -985, 2320, -1903, -1766, 2260, -252, -914, -874, 3423, -2748, -392, 1982, 1004,
      1728, 2824, -242, -3925, -3052, -1077, 1406, -4434, 1628, -1556]
  | 2 => [1, -4, 2, 8, -9, 12, -18, -24, 31, 8, 58, -32, -48, -44, -60, 136, 27, 24, -60, 24, 6, -32, 114, -232, -43, -20, 96, -24, 153, 264, -18, 24, -201, -108, -550, 224, 104, -132, 370, 160, -91, 28, 302, -112, -265, -332, 248, 48, 759, -352, -620, -768, 183, 128, -324, 688, -604, 1956, 806, 504, -1178, 516, -1440, -2232, -95, -1252, 1644, 720, 3369, -1224, -416, 904, -889, -2192, 1426, 1176, -2396, 36, -776, 2248, 14, 1860, -3318, -1128, 1746, 4028, 752, -1456,
      738, -2468, 28, -6696, -3482, -1144, 5890, -1400, 3981]
  | 3 => [0, 0, 1, -1, -7, 6, 14, -7, 8, -21, -56, 42, 36, 28, 35, -56, 6, -77, -21, 12, -144, 189, 142, -15, -14, -45, 97, 28, 35, -388, -413, -33, 280, 291, 210, 392, 52, 288, -580, -515, -222, 0, 406, -718, 405, -643, 609, 1287, -328, 329, -311, 71, -1583, 64, 678, 403, -82, -187, -155, -1388, 2534, -745, 186, 509, 80, 399, -2731, -418, -275, 2453, -208, -1844, -370, 1439, 908, 1536, 1012, -1972, 1286, 1414, -142, -5355, 976, 1109, -3702, -373, 1078, -728, 1344,
      1801, -157, 2966, -2198, 3458, -3785, -1562, 340]
  | 4 => [1, -2, -4, 8, 1, 2, 12, -40, -13, 20, 12, 64, -12, -18, -56, -40, 71, -78, 12, 32, 42, 54, 32, 48, -127, 144, -56, -272, -265, -20, 208, 248, 419, -140, 68, -160, 112, -250, -348, 296, -523, 380, -248, 48, 397, 152, 72, -344, 323, -422, 148, 296, 445, -256, 116, -600, -1588, 448, 984, 0, -506, 1164, 804, 344, -35, -1152, -2520, 720, 187, -382, -448, 248, 3395, -520, 1848, -1248, 976, 786, -1996, -2136, -994, -24, -1856, 3400, -3466, 424, -96, 1472, -434,
      1724, 8000, -2144, -3306, -3192, 2248, -1000, 1721]
  | 5 => [0, 0, 1, -3, -3, 14, -2, -9, 4, -43, 20, 58, 16, 16, -109, -20, -22, -3, 163, -68, 36, 79, 18, -125, -142, 61, -139, 128, -33, -36, 23, 345, 444, -251, -86, -416, -268, -436, 280, 195, 38, 736, -406, 390, -27, 67, -87, -431, 0, -25, 237, -579, -407, 64, 1042, -795, -582, 667, 501, 924, 1162, -623, -1430, 675, 144, -1687, -2379, 1330, -7, 1335, 1072, 1176, 150, -1175, 896, -3240, 1632, -168, -402, -1162, -802, 219, 2636, 839, -1430, 4477, 370, 712, -6196,
      703, 1015, -1766, -402, -3378, -4701, 734, 8440]
  | 6 => [0, 0, 0, 0, 1, -2, -3, 6, 0, 4, 5, -22, -5, 0, 15, 20, -7, 14, -25, 0, 7, -30, -17, 6, 32, -26, 27, 14, 44, 46, 0, -70, -134, 14, -39, 72, 0, 52, 51, -22, 78, -118, 107, -40, -84, 38, -1, -26, 5, 18, -97, 4, 81, 0, -232, 238, 310, -66, -160, 20, -237, -18, -24, -322, -47, 290, 875, -20, 166, -374, 0, -88, -542, -4, -389, 400, -623, 90, 260, 276, 222, 614, -205, -620, 968, -450, -20, 0, 936, -514, -1361, -92, 443, 446, 710, -52, -1108]
  | _ => []

private theorem vec_eq (i : Fin 7) :
    vecFor (rowShift i) (baseExp i) = vecData i := by
  fin_cases i <;> decide +kernel

private theorem row_coeff (i : Fin 7) (n : ℕ) (hn : n ≤ cutoff) :
    (RNotes.PartI.Chapter15.Entry1591Series.read (vecData i) n : ℂ) = (rowSeries ℂ (rowShift i) (baseExp i)).coeff n := by
  rw [← vec_eq i]
  exact vecFor_repC (rowShift i) (baseExp i) n hn

private def residual : PowerSeries ℂ :=
  rowSeries ℂ (rowShift 0) (baseExp 0) + rowSeries ℂ (rowShift 1) (baseExp 1) + rowSeries ℂ (rowShift 2) (baseExp 2) -
    PowerSeries.C (2:ℂ) * rowSeries ℂ (rowShift 3) (baseExp 3) -
    PowerSeries.C (2:ℂ) * rowSeries ℂ (rowShift 4) (baseExp 4) -
    PowerSeries.C (2:ℂ) * rowSeries ℂ (rowShift 5) (baseExp 5) -
    PowerSeries.C (17:ℂ) * rowSeries ℂ (rowShift 6) (baseExp 6)

private theorem small_coeff (n : ℕ) (hn : n ≤ cutoff) :
    residual.coeff n = 0 := by
  have h : RNotes.PartI.Chapter15.Entry1591Series.read (vecData 0) n +
      RNotes.PartI.Chapter15.Entry1591Series.read (vecData 1) n +
      RNotes.PartI.Chapter15.Entry1591Series.read (vecData 2) n -
      2 * RNotes.PartI.Chapter15.Entry1591Series.read (vecData 3) n -
      2 * RNotes.PartI.Chapter15.Entry1591Series.read (vecData 4) n -
      2 * RNotes.PartI.Chapter15.Entry1591Series.read (vecData 5) n -
      17 * RNotes.PartI.Chapter15.Entry1591Series.read (vecData 6) n = 0 := by
    unfold cutoff at hn
    interval_cases n <;> decide +kernel
  simp only [residual,map_add,map_sub,PowerSeries.coeff_C_mul,
    ← row_coeff 0 n hn,← row_coeff 1 n hn,← row_coeff 2 n hn,
    ← row_coeff 3 n hn,← row_coeff 4 n hn,← row_coeff 5 n hn,← row_coeff 6 n hn]
  exact_mod_cast h

private theorem realizes_row (q : ℂ) (hq : ‖q‖ < 1) (s : ℕ) (r : ℕ → ℕ) :
    Realizes q (rowSeries ℂ s r) (rowValue q s r) := by
  unfold rowSeries rowValue
  exact realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_X q s) (realizes_pow (realizes_epD q hq 1 (by decide)) (r 1))) (realizes_pow (realizes_epD q hq 2 (by decide)) (r 2))) (realizes_pow (realizes_epD q hq 4 (by decide)) (r 4))) (realizes_pow (realizes_epD q hq 17 (by decide)) (r 17))) (realizes_pow (realizes_epD q hq 34 (by decide)) (r 34))) (realizes_pow (realizes_epD q hq 68 (by decide)) (r 68))

private def qexp (f : MF) : PowerSeries ℂ :=
  UpperHalfPlane.qExpansion 1 (f:ℍ → ℂ)

private theorem qexp_row (i : Fin 7) :
    qexp (form i) = rowSeries ℂ 25 extraExp * rowSeries ℂ (rowShift i) (baseExp i) := by
  apply PowerSeries.ext
  intro n
  exact (ModularFormClass.qExpansion_coeff_unique
    (F := MF) (f := form i) (by norm_num : (0:ℝ)<1)
    (gamma0_one_mem_strictPeriods 68)
    (fun τ => by
      have h := realizes_mul (realizes_row (qp (τ:ℂ)) (qp_norm τ) 25 extraExp)
        (realizes_row (qp (τ:ℂ)) (qp_norm τ) (rowShift i) (baseExp i))
      rw [← form_apply i τ] at h
      simpa only [Realizes,qp,smul_eq_mul] using h) n).symm

private theorem qexp_add (f g : MF) : qexp (f+g)=qexp f+qexp g :=
  ModularForm.qExpansion_add (by norm_num : (0:ℝ)<1)
    (gamma0_one_mem_strictPeriods 68) f g

private theorem qexp_sub (f g : MF) : qexp (f-g)=qexp f-qexp g :=
  ModularForm.qExpansion_sub (by norm_num : (0:ℝ)<1)
    (gamma0_one_mem_strictPeriods 68) f g

private def sc (c : ℂ) (f : MF) : MF := c • f

private theorem qexp_sc (c : ℂ) (f : MF) :
    qexp (sc c f)=PowerSeries.C c*qexp f := by
  have hcoe : (↑(sc c f) : ℍ → ℂ) = c • (f:ℍ → ℂ) := by
    funext τ
    rfl
  unfold qexp
  rw [hcoe,ModularForm.qExpansion_smul (by norm_num : (0:ℝ)<1)
    (gamma0_one_mem_strictPeriods 68) c f,PowerSeries.smul_eq_C_mul]

private def mainForm : MF :=
  form 0 + form 1 + form 2 -
    sc 2 (form 3) - sc 2 (form 4) - sc 2 (form 5) - sc 17 (form 6)

private theorem qexp_main :
    qexp mainForm = rowSeries ℂ 25 extraExp * residual := by
  simp only [mainForm,qexp_add,qexp_sub,qexp_sc,qexp_row,residual]
  ring

private theorem bound68 : SturmBound 68 12 = 108 := by
  have hp : (68:ℕ).primeFactors = {2,17} := by
    have h2 : ((2:ℕ)^2).primeFactors = (2:ℕ).primeFactors := by
      first | (apply Nat.primeFactors_pow <;> decide) | decide +kernel
    rw [show (68:ℕ)=2^2*17 by decide,
      Nat.primeFactors_mul (by decide : (2:ℕ)^2 ≠ 0) (by decide : (17:ℕ) ≠ 0),h2,
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 2),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 17)] <;> decide
  norm_num [SturmBound,Gamma0_index,gamma0Rad,hp,Finset.prod_insert]

private theorem main_zero : mainForm = 0 := by
  refine sturm_theorem 68 12 (by decide) _ ?_
  intro n hn
  rw [bound68] at hn
  change (qexp mainForm).coeff n = 0
  have hs : rowSeries ℂ 25 extraExp =
      (PowerSeries.X : PowerSeries ℂ)^25 * rowSeries ℂ 0 extraExp := by
    unfold rowSeries
    simp only [pow_zero,one_mul]
    ring
  have hp (m : ℕ) (hm : m ≤ cutoff) :
      (rowSeries ℂ 0 extraExp * residual).coeff m = 0 := by
    rw [PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro t ht
    have ht' : t.1+t.2=m := Finset.HasAntidiagonal.mem_antidiagonal.mp ht
    rw [small_coeff t.2 (by omega),mul_zero]
  rw [qexp_main,hs,mul_assoc,mul_comm ((PowerSeries.X : PowerSeries ℂ)^25),
    PowerSeries.coeff_mul_X_pow']
  split_ifs with h
  · apply hp
    unfold cutoff
    omega
  · rfl

private theorem disk_identity (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    rowValue q 25 extraExp *
      (rowValue q (rowShift 0) (baseExp 0) + rowValue q (rowShift 1) (baseExp 1) + rowValue q (rowShift 2) (baseExp 2) - 2 * (rowValue q (rowShift 3) (baseExp 3)) - 2 * (rowValue q (rowShift 4) (baseExp 4)) - 2 * (rowValue q (rowShift 5) (baseExp 5)) - 17 * (rowValue q (rowShift 6) (baseExp 6))) = 0 := by
  let z : ℍ := ⟨Function.Periodic.invQParam 1 q,
    Function.Periodic.im_invQParam_pos_of_norm_lt_one (by norm_num) hq hq0⟩
  have hz : qp (z:ℂ)=q := Function.Periodic.qParam_right_inv (by norm_num) hq0
  have h := congrArg (fun g : MF => g z) main_zero
  change form 0 z + form 1 z + form 2 z -
    2 * form 3 z - 2 * form 4 z - 2 * form 5 z - 17 * form 6 z = 0 at h
  rw [form_apply 0 z,form_apply 1 z,form_apply 2 z,form_apply 3 z,form_apply 4 z,form_apply 5 z,form_apply 6 z,hz] at h
  linear_combination h

abbrev E (q : ℝ) : ℝ := qPochR q q

private theorem euler_real {x : ℝ} (hx : |x| < 1) :
    eulerDisk643 (x:ℂ)=(E x:ℂ) := by
  rw [RNotes.PartI.Chapter02.Euler251Products.poch_cast x x hx]
  unfold eulerDisk643 qPochhammerInfinity
  apply tprod_congr
  intro n
  simp [qPochhammerFactor,pow_succ,mul_comm]

private def rowReal (q : ℝ) (s : ℕ) (r : ℕ → ℕ) : ℝ :=
  q^s *
    E (q^1)^(r 1) *
    E (q^2)^(r 2) *
    E (q^4)^(r 4) *
    E (q^17)^(r 17) *
    E (q^34)^(r 34) *
    E (q^68)^(r 68)

private theorem rowValue_real (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (s : ℕ) (r : ℕ → ℕ) :
    rowValue (q:ℂ) s r = (rowReal q s r:ℂ) := by
  have hd (d : ℕ) (hn : d≠0) :
      eulerDisk643 ((q:ℂ)^d)=(E (q^d):ℂ) := by
    simpa only [Complex.ofReal_pow] using
      euler_real (RNotes.PartI.Chapter02.Euler251Products.pow_abs_lt q h0 h1 d hn)
  unfold rowValue rowReal
  rw [hd 1 (by decide),hd 2 (by decide),hd 4 (by decide),hd 17 (by decide),hd 34 (by decide),hd 68 (by decide)]
  push_cast <;> rfl

private theorem real_identity (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    rowReal q (rowShift 0) (baseExp 0) + rowReal q (rowShift 1) (baseExp 1) + rowReal q (rowShift 2) (baseExp 2) - 2 * (rowReal q (rowShift 3) (baseExp 3)) - 2 * (rowReal q (rowShift 4) (baseExp 4)) - 2 * (rowReal q (rowShift 5) (baseExp 5)) - 17 * (rowReal q (rowShift 6) (baseExp 6)) = 0 := by
  have hq : ‖(q:ℂ)‖ < 1 := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos h0] using h1
  have hq0 : (q:ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have h := disk_identity (q:ℂ) hq hq0
  simp only [rowValue_real q h0 h1] at h
  have hr : rowReal q 25 extraExp *
      (rowReal q (rowShift 0) (baseExp 0) + rowReal q (rowShift 1) (baseExp 1) + rowReal q (rowShift 2) (baseExp 2) - 2 * (rowReal q (rowShift 3) (baseExp 3)) - 2 * (rowReal q (rowShift 4) (baseExp 4)) - 2 * (rowReal q (rowShift 5) (baseExp 5)) - 17 * (rowReal q (rowShift 6) (baseExp 6))) = 0 := by
    exact_mod_cast h
  have hE (d : ℕ) (hd : d≠0) : E (q^d) ≠ 0 :=
    RNotes.PartI.Chapter02.Euler251Products.E_ne q h0 h1 d hd
  have hH : rowReal q 25 extraExp ≠ 0 := by
    unfold rowReal
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 25 h0.ne') (pow_ne_zero _ (hE 1 (by decide)))) (pow_ne_zero _ (hE 2 (by decide)))) (pow_ne_zero _ (hE 4 (by decide)))) (pow_ne_zero _ (hE 17 (by decide)))) (pow_ne_zero _ (hE 34 (by decide)))) (pow_ne_zero _ (hE 68 (by decide)))
  exact (mul_eq_zero.mp hr).resolve_left hH

/-- Cleared numerator polynomial of the inverse multiplier identity. -/
theorem degree17_cleared (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    let u := E (q^17)^2 * E (q^4) * E (q^68) * E (q^2)^3
    let v := q^2 * E q * E (q^17) * E (q^68)^2 * E (q^2)^3
    let w := E q^2 * E (q^4)^2 * E (q^34)^3
    let l := q^2 * E q * E (q^4) * E (q^17) * E (q^68) * E (q^2) * E (q^34)^2
    u^2+v^2+w^2-2*u*v-2*u*w-2*v*w=17*l^2 := by
  have h := real_identity q h0 h1
  change (q^0 * E (q^1)^0 * E (q^2)^6 * E (q^4)^2 * E (q^17)^4 * E (q^34)^0 * E (q^68)^2) + (q^4 * E (q^1)^2 * E (q^2)^6 * E (q^4)^0 * E (q^17)^2 * E (q^34)^0 * E (q^68)^4) + (q^0 * E (q^1)^4 * E (q^2)^0 * E (q^4)^4 * E (q^17)^0 * E (q^34)^6 * E (q^68)^0) - 2 * ((q^2 * E (q^1)^1 * E (q^2)^6 * E (q^4)^1 * E (q^17)^3 * E (q^34)^0 * E (q^68)^3)) - 2 * ((q^0 * E (q^1)^2 * E (q^2)^3 * E (q^4)^3 * E (q^17)^2 * E (q^34)^3 * E (q^68)^1)) - 2 * ((q^2 * E (q^1)^3 * E (q^2)^3 *
      E (q^4)^2 * E (q^17)^1 * E (q^34)^3 * E (q^68)^2)) - 17 * ((q^4 * E (q^1)^2 * E (q^2)^2 * E (q^4)^2 * E (q^17)^2 * E (q^34)^4 * E (q^68)^2)) = 0 at h
  simp only [pow_zero,pow_one,mul_one,one_mul] at h
  dsimp only
  linear_combination h

end
end RNotes.PartI.Chapter17.Degree17InverseMultiplier


