-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LG.cls_latS_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:46:40.456342+00:00
-- url     : https://prove2.me/submissions/28f44322-1adc-4320-8726-d397f2a530df

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_f0.hex_3e.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapCls

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LG
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.UG.P
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {k : ℕ}
namespace Formalism.MainNotions.Gaps.LG
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (Λ : Submodule (𝓞 E) (Fin k → E)) (t : ℕ)
    (h : ∀ x ∈ Λ, ∀ i, (t : E) * x i ∈ intOE E) :
    ∀ x ∈ latS (F := F) (v.adicCompletion F) (intV E v) Λ, ∀ i,
      (((t : ℕ) : intV E v) : E ⊗[F] v.adicCompletion F) * x i ∈ intV E v := by
  intro x hx i
  unfold latS at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    obtain ⟨e, he⟩ := h l hl i
    have h1 : (((t : ℕ) : intV E v) : E ⊗[F] v.adicCompletion F) * inclE (F := F) (v.adicCompletion F) (l i) =
        inclE (F := F) (v.adicCompletion F) (algebraMap (𝓞 E) E e) := by
      rw [he, map_mul, map_natCast]; rfl
    show (((t : ℕ) : intV E v) : E ⊗[F] v.adicCompletion F) * inclE (F := F) (v.adicCompletion F) (l i) ∈ _
    rw [h1]
    exact Subring.subset_closure (Or.inl ⟨⟨_, ⟨e, rfl⟩⟩, rfl⟩)
  | zero => rw [Pi.zero_apply, mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [Pi.add_apply, mul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [Pi.smul_apply, Subring.smul_def, smul_eq_mul, mul_left_comm]; exact mul_mem a.2 hx
end Formalism.MainNotions.Gaps.LG
