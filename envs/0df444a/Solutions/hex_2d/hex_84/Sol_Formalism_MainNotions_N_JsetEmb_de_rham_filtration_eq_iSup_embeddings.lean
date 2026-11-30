-- Prove2me | solution 1 for Formalism.MainNotions.N.JsetEmb.de_rham_filtration_eq_iSup_embeddings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:02:53.44716+00:00
-- url     : https://prove2.me/submissions/28a92a6f-95a5-4a1a-81df-6da83e579c46

import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ee.hex_85.Def_Lemmata_GeneralBFactUpperForm_Imports
import Definitions.hex_4a.hex_75.Def_Lemmata_GeneralBFactUpperVariant_Imports
import Definitions.hex_5e.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JsetEmb
import Theorems.hex_05.hex_76.Thm_Formalism_MainNotions_N_JsetEmb_de_rham_mul_one
import Theorems.hex_df.hex_db.Thm_Formalism_MainNotions_N_JsetEmb_de_rham_mul_mul
import Theorems.hex_5b.hex_4a.Thm_Formalism_MainNotions_N_JsetEmb_de_rham_mul_zero
import Theorems.hex_35.hex_0b.Thm_Formalism_MainNotions_N_JsetEmb_de_rham_mul_add
import Theorems.hex_36.hex_6d.Thm_Formalism_MainNotions_N_JsetEmb_de_rham_mul_algebraMap
import Theorems.hex_28.hex_5d.Thm_Formalism_MainNotions_N_JsetEmb_de_rham_mul_stable
import Theorems.hex_db.hex_32.Thm_Formalism_MainNotions_N_JsetEmb_de_rham_mul_filtration_stable
import Theorems.hex_e4.hex_e9.Thm_Formalism_MainNotions_N_JsetEmb_le_iSup_embedding_eigenspaces
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.JsetEmb
open Formalism.WeaklyAdmissibleFiltrations Module Polynomial TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
namespace Formalism.MainNotions.N.JsetEmb
theorem _root_.solution [CharZero Qp] (PD : PeriodData G Qp K₀ K B BdR)
    [Fintype (K →ₐ[Qp] LL)] (hcard : Fintype.card (K →ₐ[Qp] LL) = finrank Qp K)
    (ρ : Representation LL G V) (b : ℤ) :
    DdR PD ρ ⊓ FilV PD (LL := LL) (V := V) b = ⨆ τ : K →ₐ[Qp] LL, FildR PD ρ τ b := by
  have : FiniteDimensional Qp K := PD.finK
  have : Algebra.IsSeparable Qp K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let m : K →+* Module.End LL (V ⊗[Qp] BdR) :=
    { toFun := fun c => mulVdR c
      map_one' := de_rham_mul_one
      map_mul' := de_rham_mul_mul
      map_zero' := de_rham_mul_zero
      map_add' := de_rham_mul_add }
  have hm : ∀ q, m (algebraMap Qp K q) = algebraMap LL _ (algebraMap Qp LL q) := de_rham_mul_algebraMap
  refine le_antisymm ?_ (iSup_le fun τ => ?_)
  · refine (le_iSup_embedding_eigenspaces hcard m hm (DdR PD ρ ⊓ FilV PD b) fun c x hx =>
      Submodule.mem_inf.2 ⟨de_rham_mul_stable PD ρ c x (Submodule.mem_inf.1 hx).1,
        de_rham_mul_filtration_stable PD b c x (Submodule.mem_inf.1 hx).2⟩).trans (iSup_mono fun τ => ?_)
    intro x hx
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    exact ⟨⟨h1, h3⟩, h2⟩
  · intro x hx
    obtain ⟨⟨h1, -⟩, h2⟩ := hx
    exact ⟨h1, h2⟩
end Formalism.MainNotions.N.JsetEmb
