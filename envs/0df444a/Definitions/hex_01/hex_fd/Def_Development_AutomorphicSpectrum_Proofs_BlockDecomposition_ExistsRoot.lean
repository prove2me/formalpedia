-- Prove2me | Definitions.hex_01.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRoot
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRoot
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T10:43:16.682354+00:00
-- url     : https://prove2.me/theorems/01fd3498-63cd-523f-aeef-a16f966bc25e
-- title:
--   Exists Root
-- statement:
--   Definitions and structural lemmas for Exists Root, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsRoot.lean

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
namespace GlobalTheory.CompanionTheory.FKum
variable {l : ℕ} [Fact l.Prime]
def tu (A : PAlg l) : A.A →* Γ(SU A, ⊤) :=
  ((toΓ A.Ug).toMonoidHom.comp (algebraMap A.U A.Ug).toMonoidHom).comp A.sharp
abbrev gU (B : PAlg l) : SU B ⟶ Spec (CommRingCat.of B.U) := Spec.map (CommRingCat.ofHom (algebraMap B.U B.Ug))
section Main
variable {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : Model l K} {C : Type 1} [Category.{0} C]
abbrev Ao (G : C ⥤ El M.P) (c : C) : PAlg l := (G.obj c).1.obj
abbrev mp (G : C ⥤ El M.P) {c c' : C} (φ : c ⟶ c') : Ao G c ⟶ Ao G c' := (G.map φ).1.hom
abbrev sg (G : C ⥤ El M.P) {c c' : C} (φ : c ⟶ c') : SU (Ao G c') ⟶ SU (Ao G c) :=
  Spec.map (CommRingCat.ofHom (PAlg.mapUg (mp G φ)))
abbrev sgU (G : C ⥤ El M.P) {c c' : C} (φ : c ⟶ c') :
    Spec (CommRingCat.of (Ao G c').U) ⟶ Spec (CommRingCat.of (Ao G c).U) :=
  Spec.map (CommRingCat.ofHom (PAlg.mapU (mp G φ)))
variable {D : LineData M.X} {D' : LineData (gb M)} {π : D'.Y ⟶ D.Y} {G : C ⥤ El M.P}
abbrev tuU (A : PAlg l) : (A.A)ˣ →* (Γ(SU A, ⊤))ˣ := Units.map (tu A)
abbrev chU {c₁ c₂ : C} (G : C ⥤ El M.P) (ψ : c₁ ⟶ c₂) (a : ((Ao G c₁).A)ˣ) (b c : ((Ao G c₂).A)ˣ) : ((Ao G c₂).A)ˣ :=
  Units.map (PAlg.Hom.f (mp G ψ)).toMonoidHom a * b * c⁻¹
abbrev tuP (H : RIn l) (r : Roots l) (G : C ⥤ El M.P) (n : ℕ) (c : C) :
    ((Ao G c).A)ˣ →* (Γ((probe H r (G ⋙ CategoryOfElements.π _) n).U c, ⊤))ˣ := tuU (Ao G c)
end Main
end GlobalTheory.CompanionTheory.FKum


