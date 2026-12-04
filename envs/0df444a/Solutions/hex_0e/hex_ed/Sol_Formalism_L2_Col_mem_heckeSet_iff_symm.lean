-- Prove2me | solution 1 for Formalism.L2.Col.mem_heckeSet_iff_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:46:39.528183+00:00
-- url     : https://prove2.me/submissions/e32263fa-a41e-4638-8b53-6e86786f71aa

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_fe.hex_91.Def_Formalism_LocalToGlobal_Columns_NeighbourConjOfTopNeighbour
import Theorems.hex_7d.hex_d3.Thm_Formalism_L2_Col_conjugatePrime_conjugatePrime
import Theorems.hex_19.hex_e9.Thm_Formalism_L2_Col_wmp_isHeckeNbr_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
theorem _root_.solution (Q : HeightOneSpectrum (𝓞 E)) {i : ℕ} (d e : DecoSet E n ST SG) :
    e ∈ d.heckeSet Q.asIdeal i ↔ d ∈ e.heckeSet (conjPrime₂ Q).asIdeal i := by
  constructor
  · rintro ⟨h, hf, hb⟩
    exact ⟨wmp_isHeckeNbr_symm d.2.lat e.2.lat d.2.uni e.2.uni h, hf.symm, hb.symm⟩
  · rintro ⟨h, hf, hb⟩
    have h' := wmp_isHeckeNbr_symm e.2.lat d.2.lat e.2.uni d.2.uni h
    rw [conjugatePrime_conjugatePrime] at h'
    exact ⟨h', hf.symm, hb.symm⟩
end Formalism.L2.Col
