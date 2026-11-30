-- Prove2me | solution 1 for LocMassOrdLat.hR_mem_of_gens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:18:08.112491+00:00
-- url     : https://prove2.me/submissions/c587daeb-14f1-40c2-b0a9-afd02073ba7e

import Definitions.hex_3f.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_ContinuousHRRight
import Definitions.hex_59.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_LatCpt
import Theorems.hex_31.hex_d3.Thm_LocMassOrdLat_hR_zero_left
import Theorems.hex_a7.hex_ea.Thm_LocMassOrdLat_hR_add_left
import Theorems.hex_4a.hex_c1.Thm_LocMassOrdLat_hR_smul_left
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3a.hex_e9.Thm_LocMassOrdKv_oev_smul
import Theorems.hex_95.hex_82.Thm_LocMassOrdSF_finDim_FE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LocMassOrdLat
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory
  NumberField IsDedekindDomain Topology Matrix Filter
open scoped TensorProduct
attribute [local instance] LocMassOrdSF.finDim_FE LocMassOrdSF.isModTop_tens
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
namespace LocMassOrdLat
theorem _root_.solution (Λ : Set (Fin n → E)) {m : ℕ} (g : Fin m → Fin n → Fv F v ⊗[F] E)
    (hg : Submodule.span (v.adicCompletionIntegers F) (Set.range g) = latLoc (E := E) v Λ)
    (y : Fin n → Fv F v ⊗[F] E) (hy : ∀ a, hR (Fv F v) σ J (g a) y ∈ OEv (E := E) v) :
    ∀ x ∈ latLoc (E := E) v Λ, hR (Fv F v) σ J x y ∈ OEv (E := E) v := by
  intro x hx
  rw [← hg] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact hy a
  | zero =>
    rw [hR_zero_left]
    exact oev_zero v
  | add x x' _ _ h1 h2 =>
    rw [hR_add_left]
    exact oev_add v h1 h2
  | smul c x _ h =>
    have e : c • x = (c : Fv F v) • x := rfl
    rw [e, hR_smul_left]
    exact LocMassOrdKv.oev_smul v c.2 h
end LocMassOrdLat
