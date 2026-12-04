-- Prove2me | Definitions.hex_0e.hex_4b.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_KAtCompact
-- name    : Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_KAtCompact
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T12:49:54.603624+00:00
-- url     : https://prove2.me/theorems/0e4bf989-1843-5a87-a4e8-0ae80552536e
-- title:
--   KAt Compact
-- statement:
--   Definitions and structural lemmas for KAt Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/UnramifiedCohomology/KAtCompact.lean

import Definitions.hex_de.hex_0a.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_Lint
import Definitions.hex_7b.hex_bc.Def_Development_WeilBound_ThetaLifts_SmallCones_FcCols
import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_f1.hex_20.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_EvFinIdemSelf
import Definitions.hex_d3.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Kcompact
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_7c.hex_39.Thm_GlobalTheory_AdelicUnitaryTop_nonempty_homeomorph
import Theorems.hex_67.hex_7f.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_adele
import Theorems.hex_be.hex_6e.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_adeleRing_numberField
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_ae.hex_b8.Thm_GlobalTheory_SplitWeil_t2Space

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKG.Loc.KInv
open scoped TensorProduct NNReal ENNReal Matrix Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKCT PositivityTheory.ThKCT.Unf PositivityTheory.ThKG.Loc.Cone
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
attribute [local instance] PositivityTheory.ThK.kc_ring PositivityTheory.ThK.adele_t2Space PositivityTheory.ThK.kc_smul
namespace Tp
theorem ae_ring : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) _
theorem ae_smul : ContinuousSMul (AF F) (AE F E) := IsModuleTopology.toContinuousSMul (AF F) _
theorem ae_top : T2Space (AE F E) ∧ LocallyCompactSpace (AE F E) ∧ SecondCountableTopology (AE F E) := by
  haveI := GlobalTheory.AdelicUnitaryTop.t2Space_adeleRing_numberField F
  haveI := GlobalTheory.AdelicUnitaryTop.secondCountable_adele F
  obtain ⟨e⟩ := GlobalTheory.AdelicUnitaryTop.nonempty_homeomorph (F := F) (E := E) (AF F)
  exact ⟨e.isEmbedding.t2Space, e.isClosedEmbedding.locallyCompactSpace, e.secondCountableTopology⟩
theorem ae_t2 : T2Space (AE F E) := ae_top.1
theorem ae_lc : LocallyCompactSpace (AE F E) := ae_top.2.1
theorem ae_sc : SecondCountableTopology (AE F E) := ae_top.2.2
attribute [local instance] ae_ring ae_smul ae_t2 ae_lc ae_sc
end Tp
namespace US
variable {n : ℕ} {X : Spc F E n}
variable (σ X) in

def uSub (v : Pl F) : Subgroup (UA σ X.J) where
  carrier := UAt σ X (evFin F v)
  one_mem' := fun u _ => by rw [show mat (1 : UA σ X.J) = 1 from rfl, sub_self, smul_zero]
  mul_mem' := fun {a b} ha hb u hu => by
    have e : mat (a * b) - 1 = (mat a - 1) * mat b + (mat b - 1) := by
      rw [show mat (a * b) = mat a * mat b from rfl, Matrix.sub_mul, Matrix.one_mul]; abel
    rw [e, smul_add, ← Matrix.smul_mul, ha u hu, hb u hu, Matrix.zero_mul, add_zero]
  inv_mem' := fun {a} ha u hu => by
    have h1 : mat a⁻¹ * mat a = 1 := a.1.inv_mul
    have e : mat a⁻¹ - 1 = -(mat a⁻¹ * (mat a - 1)) := by rw [Matrix.mul_sub, h1, Matrix.mul_one]; abel
    rw [e, smul_neg, ← Matrix.mul_smul, ha u hu, Matrix.mul_zero, neg_zero]
end US
section Part
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {a : AF F} (ha : a * a = a)
def partI (t : (AE F E)ˣ) : (AE F E)ˣ :=
  ⟨a • t.1 + (1 - a) • 1, a • (t⁻¹).1 + (1 - a) • 1,
    by rw [mix_mul ha, Units.mul_inv, ← add_smul, add_sub_cancel, one_smul],
    by rw [mix_mul ha, Units.inv_mul, ← add_smul, add_sub_cancel, one_smul]⟩
end Part
variable {B : Base F E} {n n₁ : ℕ} {Y : Spc F E n} {Y₁ : Spc F E n₁} {H : Plane E n n₁} {i₀ i₁ r s : ℕ}
end PositivityTheory.ThKG.Loc.KInv
end


