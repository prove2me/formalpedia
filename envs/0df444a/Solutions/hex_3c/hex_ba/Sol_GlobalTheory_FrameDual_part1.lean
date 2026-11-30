-- Prove2me | solution 1 for GlobalTheory.FrameDual.part1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:47:50.511746+00:00
-- url     : https://prove2.me/submissions/da23d80b-6d0d-4dad-857e-c0e2693e267d

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_53.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeLocalBasisRealSubfield
import Theorems.hex_91.hex_61.Thm_GlobalTheory_FrameDual_herm_mulVec
import Theorems.hex_10.hex_32.Thm_GlobalTheory_FrameDual_cc_coe
import Theorems.hex_5b.hex_45.Thm_GlobalTheory_FrameDual_dot_single
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.SUCong
open GlobalTheory GlobalTheory.FrameDual
open ReciprocityTheory.ChartRestriction.G.FD
namespace GlobalTheory.FrameDual
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
    {G : Matrix (Fin r) (Fin r) E} {Λ : Submodule (𝓞 E) (Fin r → E)} (hΛ : SelfDualLat G Λ)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (P : Matrix (Fin r) (Fin r) E)
    (h1 : ∀ j, ∃ s : 𝓞 (maximalRealSubfield E), s ∉ v.asIdeal ∧
      (algebraMap (maximalRealSubfield E) E s • fun i => P i j) ∈ Λ) (i j : Fin r) :
    ∃ s : 𝓞 (maximalRealSubfield E), s ∉ v.asIdeal ∧ IsIntegral ℤ (algebraMap (maximalRealSubfield E) E s *
      (Formalism.UG.cT ((IsCMField.complexConj E).toAlgHom : E →+* E) P * Gᵀ * P) i j) := by
  obtain ⟨si, hsi, hPi⟩ := h1 i
  obtain ⟨sj, hsj, hPj⟩ := h1 j
  refine ⟨sj * si, fun h => (v.isPrime.mem_or_mem h).elim hsj hsi, ?_⟩
  have hcol : ∀ (c : E) (k : Fin r), (c • fun i => P i k) = P *ᵥ (c • Pi.single k 1) := by
    intro c k
    rw [Matrix.mulVec_smul, Matrix.mulVec_single_one]
    rfl
  have hint := (hΛ.2.2.2.2 _).2 hPj _ hPi
  rw [hcol, hcol, herm_mulVec, dot_single _ _ _ (cc_coe si)] at hint
  convert hint using 1
  push_cast
  ring
end GlobalTheory.FrameDual
