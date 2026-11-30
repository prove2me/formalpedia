-- Prove2me | Definitions.hex_2e.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LemGBInImgIff
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LemGBInImgIff
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T21:38:26.277366+00:00
-- url     : https://prove2.me/theorems/2eb157c6-ad9e-4e34-b234-1aa9d6cd053b
-- title:
--   Lem GBIn Img Iff
-- statement:
--   Definitions and structural lemmas for Lem GBIn Img Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LemGBInImgIff.lean

import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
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
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Polynomial
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
def InImg {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) (i : ZMod n) (z : W.DD T₂) : Prop :=
  ∃ x₁, Formalism.MainNotions.LiftingTheory.InNΔi W T₁ i x₁ ∧ W.map F x₁ = z
theorem lemGB_inNΔi_iff {T : LocLat G Qp LL O} {i : ZMod n} {x : W.DD T} :
    Formalism.MainNotions.LiftingTheory.InNΔi W T i x ↔ x ∈ W.NΔ T ∧ x ∈ W.Nl T i := Iff.rfl
theorem lemGB_inImg_iff {T₁ T₂ : LocLat G Qp LL O} {F : LatHom T₁.L T₂.L} {i : ZMod n} {z : W.DD T₂} :
    InImg W F i z ↔ ∃ x₁, Formalism.MainNotions.LiftingTheory.InNΔi W T₁ i x₁ ∧ W.map F x₁ = z := Iff.rfl
theorem inNΔi_add (T : LocLat G Qp LL O) (i : ZMod n) {x y : W.DD T} (hx : Formalism.MainNotions.LiftingTheory.InNΔi W T i x)
    (hy : Formalism.MainNotions.LiftingTheory.InNΔi W T i y) : Formalism.MainNotions.LiftingTheory.InNΔi W T i (x + y) := by
  obtain ⟨hx1, hx2⟩ := (lemGB_inNΔi_iff W).mp hx
  obtain ⟨hy1, hy2⟩ := (lemGB_inNΔi_iff W).mp hy
  exact (lemGB_inNΔi_iff W).mpr ⟨(W.NΔ T).add_mem hx1 hy1, (W.Nl T i).add_mem hx2 hy2⟩
theorem inNΔi_smulO (T : LocLat G Qp LL O) (i : ZMod n) (c : O) {x : W.DD T}
    (hx : Formalism.MainNotions.LiftingTheory.InNΔi W T i x) : Formalism.MainNotions.LiftingTheory.InNΔi W T i (c • x) := by
  obtain ⟨hx1, hx2⟩ := (lemGB_inNΔi_iff W).mp hx
  exact (lemGB_inNΔi_iff W).mpr ⟨(W.NΔ T).smul_mem c hx1, Submodule.smul_of_tower_mem _ c hx2⟩
theorem inImg_zero {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) (i : ZMod n) : InImg W F i 0 := by
  exact (lemGB_inImg_iff W).mpr ⟨0, (lemGB_inNΔi_iff W).mpr ⟨(W.NΔ T₁).zero_mem, (W.Nl T₁ i).zero_mem⟩,
    map_zero _⟩
theorem inImg_add {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) (i : ZMod n) {z z' : W.DD T₂}
    (hz : InImg W F i z) (hz' : InImg W F i z') : InImg W F i (z + z') := by
  obtain ⟨x, hx, rfl⟩ := (lemGB_inImg_iff W).mp hz
  obtain ⟨x', hx', rfl⟩ := (lemGB_inImg_iff W).mp hz'
  exact (lemGB_inImg_iff W).mpr ⟨x + x', inNΔi_add W T₁ i hx hx', map_add _ _ _⟩
theorem inImg_smulO {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) (i : ZMod n) (c : O)
    {z : W.DD T₂} (hz : InImg W F i z) : InImg W F i (c • z) := by
  obtain ⟨x, hx, rfl⟩ := (lemGB_inImg_iff W).mp hz
  refine (lemGB_inImg_iff W).mpr ⟨c • x, inNΔi_smulO W T₁ i c hx, ?_⟩
  first
    | exact LinearMap.map_smul_of_tower _ _ _
    | exact map_smul _ _ _
    | rw [← algebraMap_smul (LetA O n) c x, ← algebraMap_smul W.EE (algebraMap O (LetA O n) c) x, map_smul,
        algebraMap_smul, algebraMap_smul]
def imgSub {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) (i : ZMod n) : Submodule O (W.DD T₂) where
  carrier := {z | InImg W F i z}
  zero_mem' := inImg_zero W F i
  add_mem' := fun hz hz' => inImg_add W F i hz hz'
  smul_mem' := fun c _ hz => inImg_smulO W F i c hz
end Formalism.MainNotions.N.FrobeniusPowerSeries


