-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.veryAmpleBy_comp_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:18:52.03834+00:00
-- url     : https://prove2.me/submissions/5fffdcd1-55e2-49d1-a49c-c79445277967

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_6f.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIsoOfIsClosedImmersionOfThickenings
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_2c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalSectionsCompatibleSystem
import Theorems.hex_b4.hex_f0.Thm_GlobalTheory_Degen_FormalEmb_cst_comp_spec
import Theorems.hex_46.hex_66.Thm_GlobalTheory_Degen_PolyStepLocal_cst_comp_spec
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg
namespace GlobalTheory.CompanionTheory.FormalAlg
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] (g : A →+* B)
    (hg : Function.Surjective g) {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of B)) {H : LB X} {m : ℕ}
    {s : Fin (m + 1) → LB.Sec H} (h : VeryAmpleBy f H s) :
    VeryAmpleBy (f ≫ Spec.map (CommRingCat.ofHom g)) H s := by
  refine ⟨h.1, fun i => ?_⟩
  obtain ⟨ha, r, hr, hs⟩ := h.2 i
  refine ⟨ha, r, hr, fun p => ?_⟩
  obtain ⟨q, rfl⟩ := hs p
  obtain ⟨q', rfl⟩ := MvPolynomial.map_surjective g hg q
  refine ⟨q', ?_⟩
  rw [GlobalTheory.Degen.FormalEmb.cst_comp_spec, MvPolynomial.eval₂Hom_map_hom]
end GlobalTheory.CompanionTheory.FormalAlg
