-- Prove2me | Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T08:00:10.441727+00:00
-- url     : https://prove2.me/theorems/4097c148-5672-54ef-a331-4422f9fa3b25
-- title:
--   Norm Euler Poly Sub One Le
-- statement:
--   Definitions and structural lemmas for Norm Euler Poly Sub One Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NormEulerPolySubOneLe.lean

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LFun
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar aboveF)
section Factor
def eulerPoly (B : Multiset ℂˣ) (x : ℂ) : ℂ := (B.map fun b : ℂˣ => 1 - (b : ℂ) * x).prod
def eulerFac (B : Multiset ℂˣ) (x : ℂ) : ℂ := (eulerPoly B x)⁻¹
@[simp] theorem eulerPoly_zero (x : ℂ) : eulerPoly 0 x = 1 := rfl
@[simp] theorem eulerFac_zero (x : ℂ) : eulerFac 0 x = 1 := by simp [eulerFac]
@[simp] theorem eulerFac_singleton (b : ℂˣ) (x : ℂ) : eulerFac {b} x = (1 - (b : ℂ) * x)⁻¹ := by
  simp [eulerFac, eulerPoly]
end Factor
section Product
variable {K : Type} [Field K] [NumberField K]
def npow (w : HeightOneSpectrum (𝓞 K)) (z : ℂ) : ℂ := ((Ideal.absNorm w.asIdeal : ℕ) : ℂ) ^ z
theorem one_lt_absNorm (w : HeightOneSpectrum (𝓞 K)) : 1 < Ideal.absNorm w.asIdeal :=
  NumberField.HeightOneSpectrum.one_lt_absNorm w
theorem npow_ne_zero (w : HeightOneSpectrum (𝓞 K)) (z : ℂ) : npow w z ≠ 0 := fun h =>
  (one_lt_absNorm w).ne_bot (by exact_mod_cast ((Complex.cpow_eq_zero_iff _ _).1 h).1)
def npowU (w : HeightOneSpectrum (𝓞 K)) (z : ℂ) : ℂˣ := Units.mk0 (npow w z) (npow_ne_zero w z)
@[simp] theorem coe_npowU (w : HeightOneSpectrum (𝓞 K)) (z : ℂ) : (npowU w z : ℂ) = npow w z := rfl
variable (K) in

abbrev Fam : Type := HeightOneSpectrum (𝓞 K) → Multiset ℂˣ
def locL (c : Fam K) (w : HeightOneSpectrum (𝓞 K)) (s : ℂ) : ℂ := eulerFac (c w) (npow w (-s))
def eulerProd (T : Set (HeightOneSpectrum (𝓞 K))) (c : Fam K) (s : ℂ) : ℂ :=
  ∏' w : {w // w ∉ T}, locL c w s
def Converges (T : Set (HeightOneSpectrum (𝓞 K))) (c : Fam K) (s : ℂ) : Prop :=
  (∀ w ∉ T, eulerPoly (c w) (npow w (-s)) ≠ 0) ∧
    Summable fun w : {w // w ∉ T} => ‖eulerPoly (c w) (npow w.1 (-s)) - 1‖
def Bounded (T : Set (HeightOneSpectrum (𝓞 K))) (c : Fam K) (r : ℕ) (κ : ℝ) : Prop :=
  ∀ w ∉ T, (c w).card ≤ r ∧ ∀ b ∈ c w, ‖(b : ℂ)‖ ≤ ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ^ κ
def twist (c : Fam K) (z : HeightOneSpectrum (𝓞 K) → ℂˣ) : Fam K := fun w => (c w).map (z w * ·)
def seg (w : HeightOneSpectrum (𝓞 K)) (x : ℂˣ) (t : ℕ) : Multiset ℂˣ :=
  (Finset.range t).val.map fun i : ℕ => x * npowU w (((t : ℂ) - 1) / 2 - i)
def segFam (z : HeightOneSpectrum (𝓞 K) → ℂˣ) (t : ℕ) : Fam K := fun w => seg w (z w) t
variable {T : Set (HeightOneSpectrum (𝓞 K))} {c c' : Fam K} {s : ℂ}
@[simp] theorem twist_one (c : Fam K) : twist c 1 = c := by funext w; simp [twist]
@[simp] theorem card_seg (w : HeightOneSpectrum (𝓞 K)) (x : ℂˣ) (t : ℕ) : (seg w x t).card = t := by simp [seg]
theorem Bounded.twist {r : ℕ} {κ : ℝ} (h : Bounded T c r κ) {z : HeightOneSpectrum (𝓞 K) → ℂˣ}
    (hz : ∀ w ∉ T, ‖(z w : ℂ)‖ = 1) : Bounded T (twist c z) r κ := fun w hw =>
  ⟨by simpa [LFun.twist] using (h w hw).1, fun b hb => by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
    simpa [hz w hw] using (h w hw).2 a ha⟩
def IsCont (T : Set (HeightOneSpectrum (𝓞 K))) (c : Fam K) (σ : ℝ) (Λ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Λ {s | σ < s.re} ∧ ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ < s.re → Converges T c s ∧ Λ s = eulerProd T c s
def IsMerCont (T : Set (HeightOneSpectrum (𝓞 K))) (c : Fam K) (σ : ℝ) (Λ : ℂ → ℂ) : Prop :=
  MeromorphicOn Λ {s | σ < s.re} ∧ ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ < s.re → Converges T c s ∧ Λ s = eulerProd T c s
end Product
section Hecke
variable {K : Type} [Field K] [NumberField K]
open Classical in

def heckeFam (χ : HChar K) : Fam K := fun w => if χ.UnrAt w then {χ.val w} else 0
def heckeL (T : Set (HeightOneSpectrum (𝓞 K))) (χ : HChar K) (s : ℂ) : ℂ := eulerProd T (heckeFam χ) s
def zetaOff (T : Set (HeightOneSpectrum (𝓞 K))) (s : ℂ) : ℂ := eulerProd T (fun _ => {1}) s
end Hecke
section Ext
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (E) in

def above (S : Set (HeightOneSpectrum (𝓞 F))) : Set (HeightOneSpectrum (𝓞 E)) := {w | w.under (𝓞 F) ∈ S}
def Lv (c : Fam E) (v : HeightOneSpectrum (𝓞 F)) (s : ℂ) : ℂ := ∏ w ∈ aboveF (L := E) F v, locL c w s
def LS (S : Set (HeightOneSpectrum (𝓞 F))) (c : Fam E) (s : ℂ) : ℂ := eulerProd (above E S) c s
def LvTw (c : Fam E) (m : HeightOneSpectrum (𝓞 E) → ℂˣ) (v : HeightOneSpectrum (𝓞 F)) (s : ℂ) : ℂ :=
  Lv (twist c m⁻¹) v s
def LSTw (S : Set (HeightOneSpectrum (𝓞 F))) (c : Fam E) (m : HeightOneSpectrum (𝓞 E) → ℂˣ) (s : ℂ) : ℂ :=
  LS S (twist c m⁻¹) s
open Formalism.MainNotions.SchurIrreducible
variable (E) in
open Classical in

def etaU (v : HeightOneSpectrum (𝓞 F)) : ℂˣ := if IsSplit (E := E) v then 1 else -1
variable (E) in
open Classical in

def etaFam (k : ℕ) : Fam F := fun v => if IsUnram (E := E) v ∨ Even k then {etaU E v ^ k} else 0
variable (E) in

def etaL (S : Set (HeightOneSpectrum (𝓞 F))) (k : ℕ) (s : ℂ) : ℂ := eulerProd S (etaFam E k) s
variable (E) in

def dv (a b : ℕ) (v : HeightOneSpectrum (𝓞 F)) (s : ℂ) : ℂ :=
  ∏ i ∈ Finset.range a, locL (etaFam E (b + i)) v (2 * s + a - i)
variable (E) in

def dSfun (S : Set (HeightOneSpectrum (𝓞 F))) (a b : ℕ) (s : ℂ) : ℂ := ∏' v : {v // v ∉ S}, dv E a b v.1 s
variable (E) in

def dS (S : Set (HeightOneSpectrum (𝓞 F))) (a b : ℕ) : ℂ := dSfun E S a b (((b : ℂ) - a) / 2)
end Ext
example : eulerFac {Units.mk0 2 two_ne_zero, (Units.mk0 2 two_ne_zero)⁻¹} (1 / 4) = 16 / 7 := by
  simp [eulerFac, eulerPoly]; norm_num
example {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) (x : ℂˣ) : seg w x 1 = {x} := by
  have : npowU w 0 = 1 := Units.ext (by simp [npow])
  simp [seg, this]
example {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) :
    ¬ Converges (K := K) ∅ (fun _ => {1}) 0 := fun h => h.1 w (by simp) (by simp [eulerPoly, npow])
end GlobalTheory.LFun
end


