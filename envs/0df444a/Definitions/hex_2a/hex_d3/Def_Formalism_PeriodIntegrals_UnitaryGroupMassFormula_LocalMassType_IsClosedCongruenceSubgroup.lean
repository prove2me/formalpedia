-- Prove2me | Definitions.hex_2a.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IsClosedCongruenceSubgroup
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IsClosedCongruenceSubgroup
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:02:15.884912+00:00
-- url     : https://prove2.me/theorems/2ad34bcf-737e-503d-9fe5-669e45249593
-- title:
--   Is Closed Congruence Subgroup
-- statement:
--   Definitions and structural lemmas for Is Closed Congruence Subgroup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IsClosedCongruenceSubgroup.lean

import Definitions.hex_34.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_UnitaryLocalMassIdentity
import Definitions.hex_3f.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_ContinuousHRRight
import Theorems.hex_ff.hex_7a.Thm_LocMassOrdSF_lc_tens
import Theorems.hex_f7.hex_c2.Thm_LocMassOrdSF_locallyCompact_Fv
import Theorems.hex_9a.hex_7d.Thm_LocMassOrdSF_sc_tens
import Theorems.hex_78.hex_f4.Thm_LocMassOrdSF_secondCountable_Fv
import Theorems.hex_76.hex_f2.Thm_LocMassOrdSF_t2_tensor_product

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.LocMassTypM
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol MeasureTheory NumberField IsDedekindDomain
  Topology Filter
open scoped TensorProduct
open PI.LocMassTypW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
section Inst
variable (v : HeightOneSpectrum (𝓞 F))
theorem t2Space_fv : T2Space (Fv F v) := inferInstance
theorem t2Space_fv_tensorProduct : T2Space (Fv F v ⊗[F] E) := by
  haveI := t2Space_fv (F := F) v
  haveI : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  exact LocMassOrdSF.t2_tensor_product (F := F) (E := E) (R := Fv F v)
theorem sc_tensV : SecondCountableTopology (Fv F v ⊗[F] E) := by
  haveI := LocMassOrdSF.secondCountable_Fv (F := F) (v := v)
  haveI : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  exact LocMassOrdSF.sc_tens (F := F) (E := E) (R := Fv F v)
theorem lc_tensV : LocallyCompactSpace (Fv F v ⊗[F] E) := by
  haveI := t2Space_fv (F := F) v
  haveI : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  haveI := LocMassOrdSF.locallyCompact_Fv (F := F) (v := v)
  exact LocMassOrdSF.lc_tens (F := F) (E := E) (R := Fv F v)
theorem borel_tensV : BorelSpace (Fv F v ⊗[F] E) := ⟨rfl⟩
end Inst
attribute [local instance] t2Space_fv_tensorProduct sc_tensV lc_tensV borel_tensV
section HATop
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
end HATop
section Lat
variable {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
def P2 (a : ℕ) : Set (Fin a → Fin n → Fv F v ⊗[F] E) :=
  {X | ∀ c : Fin a → Fv F v ⊗[F] E, (∑ i, c i • X i) ∈ latLoc (E := E) v Λ →
    ∀ i, c i ∈ OEv (E := E) v}
def Sg (g a : ℕ) : Set (Fin a → Fv F v ⊗[F] E) :=
  (Set.univ.pi fun _ => (fun x : Fv F v ⊗[F] E => (g : Fv F v) • x) ⁻¹' OEv (E := E) v) ∩
    {c | ∃ i, c i ∉ OEv (E := E) v}
end Lat
section K1
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
  (Λ : Set (Fin n → E))
end K1
end PI.LocMassTypM


