-- Prove2me | solution 1 for GlobalTheory.Mass.RowEx.exists_unimodular_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:05:14.84175+00:00
-- url     : https://prove2.me/submissions/d1c0014e-1230-42e1-953d-2a0e35fa8fe7

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_31.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CyclicDiscriminantLatticesFormOneGenus
import Definitions.hex_da.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeUnimodular
import Definitions.hex_27.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularGe
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_ac.hex_47.Thm_Formalism_HermitianLatticesTheory_dualBasic
import Theorems.hex_6d.hex_1a.Thm_Formalism_HermitianLatticesTheory_dualLattice
import Theorems.hex_6d.hex_93.Thm_GlobalTheory_IntTerm_Transp_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.RowEx
open GlobalTheory.Mass.RowPerp
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.Mass.RowEx
theorem _root_.solution {h : V →ₗ⋆[K] V →ₗ[K] K} (hs : h.IsSymm) (hn : h.Nondegenerate)
    {M : Submodule (𝓞 K) V} (hM : Submodule.IsLattice K M) (hu : IsUnimodular h M)
    {G : Submodule (𝓞 K) V} (hG : G.FG) (hi : G ≤ dual h G) :
    ∃ Λ : Submodule (𝓞 K) V, Submodule.IsLattice K Λ ∧ IsUnimodular h Λ ∧ G ≤ Λ := by
  have hsup := (dualBasic (𝓞 K) K V h hs star_algebraMap_ringOfIntegers_mem_range).2.2.1
  have lat : ∀ A : Submodule (𝓞 K) V, Submodule.IsLattice K A → Submodule.IsLattice K (A ⊔ G : Submodule (𝓞 K) V) :=
    fun A hA => ⟨hA.fg.sup hG, top_le_iff.1 (hA.span_eq_top.ge.trans
      (Submodule.span_mono (le_sup_left (a := A) (b := G))))⟩
  obtain ⟨h1, h2, -⟩ := dualLattice (𝓞 K) K V h hs hn star_algebraMap_ringOfIntegers_mem_range _ (lat M hM)
  refine ⟨dual h (M ⊔ G) ⊔ G, lat _ h1, ?_, le_sup_right⟩
  unfold IsUnimodular at hu ⊢
  rw [hsup, h2, hsup, hu, sup_comm M G, sup_comm _ G, sup_inf_assoc_of_le _ hi]
end GlobalTheory.Mass.RowEx
