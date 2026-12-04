-- Prove2me | Definitions.hex_3f.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PResExists
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_PResExists
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T15:57:32.218337+00:00
-- url     : https://prove2.me/theorems/3f2e2754-567a-5542-91c0-42e32fe9393a
-- title:
--   PRes Exists
-- statement:
--   Definitions and structural lemmas for PRes Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PResExists.lean

import Mathlib
import Definitions.hex_21.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StResExists
import Definitions.hex_24.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_JacMinorC
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_77.hex_46.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_SchemeRes
import Definitions.hex_34.hex_e9.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ConeChart
import Definitions.hex_f3.hex_da.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjLogResCOfCR
import Definitions.hex_a7.hex_3a.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IfaceInh
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_6b.hex_52.Thm_ReciprocityTheory_AnForm_R_WData_comp_eq
import Theorems.hex_1b.hex_40.Thm_ReciprocityTheory_AnForm_R_WData_compat
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_6b.hex_fb.Thm_ReciprocityTheory_AnForm_R_WData_inj
import Theorems.hex_3c.hex_7f.Thm_ReciprocityTheory_AnForm_R_WData_inv
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding
import Theorems.hex_b4.hex_96.Thm_ReciprocityTheory_AnForm_R_WData_isOpen_alt_bis
import Theorems.hex_f0.hex_fc.Thm_ReciprocityTheory_AnForm_R_WData_le_bd
import Theorems.hex_69.hex_5a.Thm_ReciprocityTheory_AnForm_R_WData_lift_mem
import Theorems.hex_eb.hex_55.Thm_ReciprocityTheory_AnForm_R_WData_lift_one
import Theorems.hex_15.hex_e6.Thm_ReciprocityTheory_AnForm_R_WData_mult
import Theorems.hex_6c.hex_78.Thm_ReciprocityTheory_AnForm_R_WData_surj
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_11.hex_ee.Thm_ReciprocityTheory_AnForm_R_WData_zero_bd
import Theorems.hex_5e.hex_a9.Thm_ReciprocityTheory_AnForm_R_locRing_bot_dim
import Theorems.hex_9e.hex_a7.Thm_ReciprocityTheory_AnForm_R_locRing_bot_regular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing)
section
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
theorem isEmpty_sigma [IsEmpty K] : IsEmpty (Σ k, ι k) := ⟨fun q => isEmptyElim q.1⟩
attribute [local instance] _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.isEmpty_sigma
def emptyAlgRes [IsEmpty K] : ReciprocityTheory.AnForm.R.AlgRes ι (⊥ : Ideal (MRing ι ℂ)) ⊤ 0 where
  M := Unit
  n := 1
  amb _ := 0
  ideal _ := ⊥
  src _ := Set.univ
  isOpen_alt_bis _ := isOpen_univ
  cover _ := ⟨0, Set.mem_univ _⟩
  coord _ _ := 0
  isEmbedding _ := Topology.IsEmbedding.of_subsingleton _
  image _ := by
    ext y
    constructor
    · rintro - h hh
      rw [Ideal.mem_bot] at hh
      simp [hh]
    · intro _
      exact ⟨(), Set.mem_univ _, Subsingleton.elim _ _⟩
  trans _ _ _ _ := ⟨1, fun l => l.elim0, by simp, fun _ _ _ l => l.elim0⟩
  regular _ _ _ := ReciprocityTheory.AnForm.R.locRing_bot_regular _
  dim _ _ _ := by
    rw [ReciprocityTheory.AnForm.R.locRing_bot_dim]
    rfl
  lift _ q := isEmptyElim q.1
  lift_one _ := ⟨fun k => isEmptyElim k, fun k => isEmptyElim k⟩
  lift_mem _ _ _ := ⟨fun k => isEmptyElim k, fun f hf => by rw [Ideal.mem_bot.mp hf, map_zero]⟩
  compat _ _ _ _ := ⟨fun k => isEmptyElim k, fun k => isEmptyElim k, funext fun q => isEmptyElim q.1⟩
  surj _ _ _ := ⟨0, (), Set.mem_univ _, fun k => isEmptyElim k, fun k => isEmptyElim k,
    funext fun q => isEmptyElim q.1⟩
  inj _ _ x _ x' _ _ _ := Subsingleton.elim x x'
  inv _ _ _ _ _ hp := ⟨Set.univ, isOpen_univ, Set.mem_univ _, subset_rfl, 1, fun l => l.elim0,
    fun _ _ => ⟨hp, by simp, fun l => l.elim0⟩⟩
  bd _ := ⊤
  le_bd _ := le_top
  zero_bd _ _ _ := ⟨fun h => absurd (h 1 Submodule.mem_top) (by simp),
    fun h => absurd (h.2 1 Submodule.mem_top) (by simp)⟩
  rc := 0
  comp k := k.elim0
  sncAt _ _ _ := ptSnc _
  comp_eq _ _ _ := ⟨Set.univ, isOpen_univ, Set.mem_univ _, subset_rfl, fun k => k.elim0⟩
  mult f _ _ hfP _ := by
    have hc : coeff 0 f ≠ 0 := fun h0 => hfP (by rw [Ideal.mem_bot, eq_C_of_isEmpty f, h0, map_zero])
    refine ⟨fun k => k.elim0, fun i x hx => ⟨algebraMap _ _ (bind₁ (fun q : Σ k, ι k =>
      (isEmptyElim q.1 : MvPolynomial (Fin 0) ℂ)) f), ?_, ?_⟩⟩
    · rw [eq_C_of_isEmpty f, bind₁_C_right]
      exact ((isUnit_iff_ne_zero.mpr hc).map C).map _
    · simp only [ptSnc, Finset.prod_empty, mul_one]
end
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter


