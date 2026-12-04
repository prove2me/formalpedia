-- Prove2me | Definitions.hex_04.hex_e6.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ChartSt
-- name    : Development_WeilBound_ThetaLifts_SphericalLattices_ChartSt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T13:40:10.222488+00:00
-- url     : https://prove2.me/theorems/04e63f78-89cf-59fc-978d-dd5f78f2020f
-- title:
--   Chart St
-- statement:
--   Definitions and structural lemmas for Chart St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/ChartSt.lean

import Definitions.hex_1e.hex_70.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocModSt
import Definitions.hex_9f.hex_14.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.Sph.M2
open scoped Matrix
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  PositivityTheory.ThK PositivityTheory.ThKH.Iwas
def ChartSt : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (r s m : ℕ) (W : Spc F E (m + m)), B.IsGood σ → W.IsSkew σ B r s →
    ∀ (v : Pl F) (w : HeightOneSpectrum (𝓞 E)), Formalism.UG.IsInertAt F E v w → ∀ (h : w.under (𝓞 F) = v)
    (c : w.adicCompletion E →+* w.adicCompletion E), IsConjAt σ h c →
    ∀ (Cy : Matrix (Fin (m + m)) (Fin m) (AE F E)), IsLagAt σ W v Cy →
    ∃ Φ : UA σ W.J →* GL (Fin m ⊕ Fin m) (w.adicCompletion E),
      (∀ g, Φ g ∈ GW (w.adicCompletion E) c m) ∧
      (∀ g ∈ USub σ W v, ∀ g' ∈ USub σ W v, Φ g = Φ g' → g = g') ∧
      (∀ M ∈ GW (w.adicCompletion E) c m, ∃ g ∈ USub σ W v, Φ g = M) ∧
      (∀ g ∈ USub σ W v, g ∈ KSub σ W v ↔ Φ g ∈ IntGL (w.adicCompletion E) m) ∧
      (∀ g ∈ USub σ W v, g ∈ PositivityTheory.Sph.PSub σ W v Cy ↔ Φ g ∈ PW (w.adicCompletion E) c m) ∧
      ∀ p ∈ PositivityTheory.Sph.PSub σ W v Cy, ∀ t : Matrix (Fin m) (Fin m) (AE F E), mat p * Cy = Cy * t →
        ((Φ p : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (w.adicCompletion E)).toBlocks₁₁).det = piE h t.det
end PositivityTheory.Sph.M2
end


