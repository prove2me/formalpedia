-- Prove2me | Definitions.hex_92.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfNat
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfNat
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T10:16:01.783007+00:00
-- url     : https://prove2.me/theorems/9263dab8-a068-462c-a0d8-436f2da935ef
-- title:
--   Frame Pf Nat
-- statement:
--   Definitions and structural lemmas for Frame Pf Nat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfNat.lean

import Definitions.hex_8b.hex_4f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfPhi
import Definitions.hex_ab.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_InvLiftPfA
import Definitions.hex_eb.hex_95.Def_Formalism_SharpRestriction_LevelLetterCocycles_ClassMapStep
import Theorems.hex_40.hex_ce.Thm_Formalism_MainNotions_N_Ln34_map_letA_smul
import Theorems.hex_84.hex_37.Thm_Formalism_MainNotions_N_Ln34_mem_NcS
import Theorems.hex_f4.hex_2d.Thm_Formalism_MainNotions_N_Ln34_mem_PiNS
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
section Local
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n}
section Map
variable {T₁ T₂ : LocLat G Qp LL O} (f : LatHom T₁.L T₂.L)
    (hfN : ∀ x ∈ W.N T₁, W.map f x ∈ W.N T₂) (π' : LetA O n) (c : ZMod n)
include hfN in
theorem framepf_map_NcS (i : ZMod n) {x : W.DD T₁} (hx : x ∈ NcS W T₁ i) : W.map f x ∈ NcS W T₂ i := by
  rw [mem_NcS] at hx ⊢
  refine ⟨hfN x hx.1, fun δ hδ => ?_, ?_⟩
  · rw [← W.map_γ, hx.2.1 δ hδ]
  · rw [← map_letA_smul, hx.2.2]
include hfN in
theorem framepf_map_PiNS (k : ℕ) {x : W.DD T₁} (hx : x ∈ PiNS W T₁ π' k) :
    W.map f x ∈ PiNS W T₂ π' k := by
  rw [mem_PiNS] at hx ⊢
  obtain ⟨⟨y, hy, hye⟩, hΔ⟩ := hx
  refine ⟨⟨W.map f y, hfN y hy, ?_⟩, fun δ hδ => ?_⟩
  · rw [← map_letA_smul, hye]
  · rw [← W.map_γ, hΔ δ hδ]
def framepf_Lmap : LcQ W T₁ π' c →ₗ[O] LcQ W T₂ π' c :=
  Submodule.mapQ _ _
    (((W.map f).restrictScalars O).restrict (p := NcS W T₁ (c - 1)) (q := NcS W T₂ (c - 1))
      fun _ hx => framepf_map_NcS f hfN (c - 1) hx)
    fun _ hx => framepf_map_PiNS f hfN π' 1 hx
end Map
section One
variable {T : LocLat G Qp LL O} (π' : LetA O n) (c : ZMod n)
end One
section Nat
variable {T₁ T₂ : LocLat G Qp LL O} (f : LatHom T₁.L T₂.L)
    (hfN : ∀ x ∈ W.N T₁, W.map f x ∈ W.N T₂) (π' Eπ : LetA O n) (h' M : ℕ) (c : ZMod n)
variable (Ψ₁ : W.EE ⊗[O] LcQ W T₁ π' c →ₗ[W.EE] W.DD T₁) (Ψ₂ : W.EE ⊗[O] LcQ W T₂ π' c →ₗ[W.EE] W.DD T₂)
    (hnat : ∀ x ∈ LamLA W T₁ π' Eπ h' c ⊤,
      Ψ₂ ((framepf_Lmap f hfN π' c).lTensor W.EE x) - W.map f (Ψ₁ x) ∈ JP W T₂ π' Eπ h' M c)
end Nat
end Local
end Formalism.MainNotions.N.Ln34
end


