-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Hodge.WedgeFieldGeo.wedgeField_of_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T11:48:32.377338+00:00
-- url     : https://prove2.me/submissions/7c76857d-262d-4231-ac32-b11f529247f3

import Mathlib
import Definitions.hex_c7.hex_02.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_H1DimGeAbelianDim
import Definitions.hex_5c.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WedgeOfBijective
import Definitions.hex_8a.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WedgeFieldOfField
import Theorems.hex_b5.hex_ed.Thm_GlobalTheory_CompanionTheory_Hodge_WedgeField_exists_finite_sys
import Theorems.hex_e6.hex_9b.Thm_GlobalTheory_CompanionTheory_Hodge_WedgeField_vb_of_bijective
import Theorems.hex_1a.hex_e0.Thm_GlobalTheory_CompanionTheory_Hodge_WedgeField_wedge_of_bijective
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_FamSiegel_proper
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory.CompanionTheory.Hodge.WedgeField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.WedgeFieldGeo
namespace GlobalTheory.CompanionTheory.Hodge.WedgeFieldGeo
theorem _root_.solution :
    DescentSt → LowSt → SteinSt → H1StructureFieldDim → VanSt → HopfSt → HopfFieldSt → WedgeFieldSt := by
  intro hD hL hS hH1 hV hHopf hHF R _ A _ g hA hg hR
  haveI : IsAbelianScheme A := hA
  haveI : IsProper A.hom := IsAbelianScheme.proper
  haveI : CompactSpace (Sp R) := by
    unfold Sp
    infer_instance
  haveI : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  obtain ⟨P, iP, hfin, ⟨S⟩⟩ := exists_finite_sys A.hom
  letI := iP
  haveI := hfin
  have hQ : AllQIso (resSys A.hom S) := hD R A.left A.hom inferInstance P S
  obtain ⟨h1, h2, hSt⟩ := hL R _ _ _ _ (resSys A.hom S) hQ
  have hStein : Stein (OSys A.hom S) := hSt.mp (hS R A g hA hg)
  have hvb : VB R (H1 (OSys A.hom S)) g := vb_of_bijective (resSys A.hom S) h1 (hH1 R A g hA hg hR)
  have hvan : ∀ n : ℕ, g ≤ n → Function.Exact (dn (OSys A.hom S) n) (dn (OSys A.hom S) (n + 1)) :=
    fun n hn => hV R A g hA hg hR P S n hn
  have hh : Hopf (OSys A.hom S) (IsField R) := hHopf R A g hA hg P S
  rw [eq_true hR] at hh
  exact wedge_of_bijective (resSys A.hom S) h1 h2 (hHF R P (OSys A.hom S) g hR hStein hvb hvan hh)
end GlobalTheory.CompanionTheory.Hodge.WedgeFieldGeo
