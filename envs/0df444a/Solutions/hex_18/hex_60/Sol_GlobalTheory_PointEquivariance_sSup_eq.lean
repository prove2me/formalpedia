-- Prove2me | solution 1 for GlobalTheory.PointEquivariance.sSup_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:25:40.549167+00:00
-- url     : https://prove2.me/submissions/c059747f-e987-4bc7-93f3-43d6a8b0cc08

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.PointEquivariance
variable {K V ι : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι K V) (X X' : InfinitePlace K → Matrix ι ι ℂ)
  (Φ : Submodule (𝓞 K) V ≃o Submodule (𝓞 K) V)
omit [NumberField K] [StarRing K] [Module K V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.PointEquivariance
theorem _root_.solution (A : Submodule (𝓞 K) V) (p p' : Submodule (𝓞 K) V → Prop) (hp : ∀ N, p' (Φ N) ↔ p N) :
    sSup {N | N ≤ Φ A ∧ N ≠ ⊥ ∧ p' N} = Φ (sSup {N | N ≤ A ∧ N ≠ ⊥ ∧ p N}) := by
  rw [OrderIso.map_sSup Φ, ← sSup_image]
  congr 1
  ext N
  constructor
  · rintro ⟨hN, h0, hpN⟩
    refine ⟨Φ.symm N, ⟨Φ.symm_apply_le.2 hN, fun h => h0 ?_, ?_⟩, Φ.apply_symm_apply N⟩
    · rw [← Φ.apply_symm_apply N, h, Φ.map_bot]
    · rw [← hp, Φ.apply_symm_apply]
      exact hpN
  · rintro ⟨M, ⟨hM, h0, hpM⟩, rfl⟩
    refine ⟨Φ.le_iff_le.2 hM, fun h => h0 ?_, (hp M).2 hpM⟩
    rw [← Φ.map_bot] at h
    exact Φ.injective h
end GlobalTheory.PointEquivariance
