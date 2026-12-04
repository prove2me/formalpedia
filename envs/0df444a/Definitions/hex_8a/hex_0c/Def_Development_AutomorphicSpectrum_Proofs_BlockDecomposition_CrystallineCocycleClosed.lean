-- Prove2me | Definitions.hex_8a.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineCocycleClosed
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineCocycleClosed
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T15:18:13.810418+00:00
-- url     : https://prove2.me/theorems/8a0c6dba-80d4-5bb0-8a95-b9ee1d7d85be
-- title:
--   Crystalline Cocycle Closed
-- statement:
--   Definitions and structural lemmas for Crystalline Cocycle Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CrystallineCocycleClosed.lean

import Mathlib
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_3f.hex_92.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_DatPull
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_36.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerLogMultiplicativeStatement
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb GroundTheory.PAdicHodge
noncomputable section
namespace GlobalTheory.CompanionTheory.CocCls
open CrystallineSemistableComparison.B
section Ring
variable {A A' : Type} [CommRing A] [CommRing A'] {J : Ideal A} {J' : Ideal A'}
end Ring
section Nil
end Nil
section Line
variable {X : Scheme.{0}} (D : E.LineData X)
def uq {A : Type} [CommRing A] (a b : Spec (CommRingCat.of A) ⟶ D.Y) (h : a ≫ D.f = b ≫ D.f) : Aˣ :=
  Units.map (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom.toMonoidHom (D.u a b h)
variable {A A' : Type} [CommRing A] [CommRing A']
end Line
section Cocycle
variable {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {b : Base} {ht : b.t = 1}
  {κ : O →+* b.R ⧸ b.I} {C : Type 1} [Category.{0} C] {G : C ⥤ Thick ((schFn q).cr b ht κ)} {D : E.LineData X}
theorem thPt_map {T T' : Thick ((schFn q).cr b ht κ)} (φ : T ⟶ T') : thSp φ ≫ thPt T = thPt T' :=
  congrArg (fun z => z.1.2) φ.pt
abbrev red (T : C) (G : C ⥤ Thick ((schFn q).cr b ht κ)) : ((G.obj T).B)ˣ →* ((G.obj T).B ⧸ (G.obj T).J)ˣ :=
  Units.map (Ideal.Quotient.mk (G.obj T).J).toMonoidHom
abbrev um {T T' : C} (φ : T ⟶ T') (G : C ⥤ Thick ((schFn q).cr b ht κ)) : ((G.obj T).B)ˣ →* ((G.obj T').B)ˣ :=
  Units.map (G.map φ).φ.toMonoidHom
theorem hh (Λ : CLift G D) {T T' : C} (φ : T ⟶ T') : (thSp (G.map φ) ≫ Λ.p T) ≫ D.f = Λ.p T' ≫ D.f := by
  rw [Category.assoc, Λ.hp, Λ.hp, thPt_map]
def Rf (Λ : CLift G D) {T₀ T₁ T₂ : C} (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂) (k : T₀ ⟶ T₂) : ((G.obj T₂).B)ˣ :=
  um g G (Λ.w f) * Λ.w g * (Λ.w k)⁻¹
section Ind
variable (Λ Λ' : CLift G D) (v : ∀ T : C, ((G.obj T).B)ˣ)
def Ef {T T' : C} (φ : T ⟶ T') : ((G.obj T').B)ˣ :=
  Λ.w φ * v T' * (um φ G (v T))⁻¹ * (Λ'.w φ)⁻¹
variable {Λ Λ' v}
variable (Λ Λ' v)
def yc {R : Type} [CommRing R] (c : R →+* b.R) (N : ℕ) : CH.Cn (G ⋙ B.OM _ c) 1 :=
  fun s => (dlog (G.obj (s.obj (Fin.last 1))).δ N (Ef Λ Λ' v (s.map' 0 1)).val : (G.obj (s.obj (Fin.last 1))).B)
variable {Λ Λ' v}
end Ind
end Cocycle
end GlobalTheory.CompanionTheory.CocCls


