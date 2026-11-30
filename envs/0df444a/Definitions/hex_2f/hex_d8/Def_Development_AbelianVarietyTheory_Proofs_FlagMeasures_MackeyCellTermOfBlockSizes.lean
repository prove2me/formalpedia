-- Prove2me | Definitions.hex_2f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MackeyCellTermOfBlockSizes
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MackeyCellTermOfBlockSizes
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T21:33:14.748067+00:00
-- url     : https://prove2.me/theorems/2fd86cb6-8040-52ca-96cf-90204cf4d8af
-- title:
--   Mackey Cell Term Of Block Sizes
-- statement:
--   Definitions and structural lemmas for Mackey Cell Term Of Block Sizes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MackeyCellTermOfBlockSizes.lean

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_87.hex_29.Thm_GlobalTheory_GLm_ParBasic_inPar_iff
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
namespace GlobalTheory.GLm.Cell
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
theorem entN_fin {n : ℕ} (M : Mt g n) (u v : Fin n) : entN M u v = M u v := by
  simp [entN]
theorem inPar_iff {a n : ℕ} (M : Mt g n) : InPar a M ↔ ∀ u v, v < a → a ≤ u → u < n → entN M u v = 0 := by
  constructor
  · intro h u v hv hu hn
    have := h ⟨u, hn⟩ ⟨v, by omega⟩ hv hu
    rw [← entN_fin M] at this; exact this
  · intro h i j hj hi
    rw [← entN_fin M]; exact h _ _ hj hi i.2
def cj (a c i : ℕ) {n : ℕ} (M : Mt g n) : Mt g n := fun u v => entN M (sigI a c i u) (sigI a c i v)
def bld {R : Type} [Zero R] (p q r : ℕ) (Z Z' T T' E : ℕ → ℕ → R) (u v : ℕ) : R :=
  if u < p + q then
    (if v < p + q then Z u v else if u < p then
      (if v < p + q + r then T u (v - q) else E u (v - (p + q + r)))
      else (if v < p + q + r then 0 else T' (u - p) (v - (p + r))))
  else (if v < p + q then 0 else Z' (u - (p + q)) (v - (p + q)))
def entR {p s : ℕ} (E : Fin p → Fin s → ZMod g) (u v : ℕ) : ZMod g :=
  if h : u < p ∧ v < s then E ⟨u, h.1⟩ ⟨v, h.2⟩ else 0
def Ov (a b : ℕ) {n : ℕ} (x : Mt g n) (h₁ : Mt g a) (h₂ : Mt g b) : Prop :=
  InPar a x ∧ tl a x = h₁ ∧ br a b x = h₂
theorem Ov.z {a b n : ℕ} {x : Mt g n} {h₁ : Mt g a} {h₂ : Mt g b} (h : Ov a b x h₁ h₂) (u v : ℕ)
    (hv : v < a) (hu : a ≤ u) (hn : u < n) : entN x u v = 0 := (inPar_iff x).1 h.1 u v hv hu hn
def bM (p q r s : ℕ) (z : Mt g (p + q)) (z' : Mt g (r + s)) (t : Mt g (p + r)) (t' : Mt g (q + s))
    (E : Fin p → Fin s → ZMod g) : Mt g (p + q + (r + s)) :=
  fun u v => bld p q r (entN z) (entN z') (entN t) (entN t') (entR E) u v
def cor (p q r s : ℕ) {n : ℕ} (M : Mt g n) : Fin p → Fin s → ZMod g := fun u v => entN M u (p + q + r + v)
abbrev Tup (g p q r s : ℕ) : Type :=
  (Fin p → Fin s → ZMod g) × ((Gn g p × Gn g r) × (Gn g q × Gn g s)) ×
    Gn g (p + q) × Gn g (r + s) × Gn g (p + r) × Gn g (q + s)
def Good {p q r s : ℕ} (τ : Tup g p q r s) : Prop :=
  Ov p q (τ.2.2.1 : Mt g (p + q)) τ.2.1.1.1 τ.2.1.2.1 ∧ Ov r s (τ.2.2.2.1 : Mt g (r + s)) τ.2.1.1.2 τ.2.1.2.2 ∧
    Ov p r (τ.2.2.2.2.1 : Mt g (p + r)) τ.2.1.1.1 τ.2.1.1.2 ∧ Ov q s (τ.2.2.2.2.2 : Mt g (q + s)) τ.2.1.2.1 τ.2.1.2.2
def asm {p q r s : ℕ} (τ : Tup g p q r s) : Mt g (p + q + (r + s)) :=
  bM p q r s τ.2.2.1 τ.2.2.2.1 τ.2.2.2.2.1 τ.2.2.2.2.2 τ.1
end GlobalTheory.GLm.Cell
namespace GlobalTheory.GLm
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
end GlobalTheory.GLm


