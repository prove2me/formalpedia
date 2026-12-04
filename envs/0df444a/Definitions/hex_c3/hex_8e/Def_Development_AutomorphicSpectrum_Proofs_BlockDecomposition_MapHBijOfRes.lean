-- Prove2me | Definitions.hex_c3.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHBijOfRes
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHBijOfRes
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T18:12:16.532157+00:00
-- url     : https://prove2.me/theorems/c38ed494-df1e-503c-b011-af63427d6d62
-- title:
--   Map HBij Of Res
-- statement:
--   Definitions and structural lemmas for Map HBij Of Res, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapHBijOfRes.lean

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ed.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMapStatement
import Theorems.hex_11.hex_9f.Thm_CrystallineSemistableComparison_Auxfb_hom_ext
import Theorems.hex_4d.hex_34.Thm_CrystallineSemistableComparison_Auxfc_E1
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace GlobalTheory.CompanionTheory.LocCmp
variable {R : Type} [CommRing R] {C C' : Type 1} [Category.{0} C] [Category.{0} C']
  {Φ : PDF R C} {Φ' : PDF R C'} {c : IdF Φ'.A}
def Gpt (m : QMor Φ Φ' c) {d : ℕ} (E : Frame Φ d) (E' : Frame Φ' d) (e : E.D ⟶ m.G.obj E'.D) : Pt E' ⥤ Pt E where
  obj X := ⟨m.G.obj X.T, e ≫ m.G.map X.s⟩
  map {X Y} f := m.G.map (show X.T ⟶ Y.T from f)
  map_id X := m.G.map_id X.T
  map_comp f g := m.G.map_comp f g
section Cut
variable (m : QMor Φ Φ' c) {d : ℕ} {E : Frame Φ (d + 1)} {E' : Frame Φ' (d + 1)} {e : E.D ⟶ m.G.obj E'.D}
theorem τ_zero (he : m.Fr E E' e) {T : C'} (s s' : E'.D ⟶ T) (h : E'.τ 0 s s' = 0) :
    E.τ 0 (e ≫ m.G.map s) (e ≫ m.G.map s') = 0 := by
  apply m.inj T
  rw [he 0 s s', h, map_zero, map_zero]
def Gcut (he : m.Fr E E' e) : Cut E' ⥤ Cut E where
  obj Y := ⟨m.G.obj Y.T, e ≫ m.G.map Y.s⟩
  map {X Y} φ := ⟨m.G.map φ.1, by
    have := τ_zero m he (X.s ≫ φ.1) Y.s φ.2
    rwa [m.G.map_comp, ← Category.assoc] at this⟩
  map_id X := Cut.hom_ext (m.G.map_id X.T)
  map_comp f g := Cut.hom_ext (m.G.map_comp f.1 g.1)
def m1 (he : m.Fr E E' e) : QMor (Cut.Φ1 E) (Cut.Φ1 E') (c.res (Cut.U E')) where
  G := Gcut m he
  ρ Y := m.ρ Y.T
  inj Y := m.inj Y.T
  nat φ x y h := m.nat φ.1 x y h
  dp Y k x y hx hy h := m.dp Y.T k x y hx hy h
def e1 (he : m.Fr E E' e) : (Cut.E1 E).D ⟶ (m1 m he).G.obj (Cut.E1 E').D :=
  ⟨e, by
    change E.τ 0 (𝟙 E.D ≫ e) (e ≫ m.G.map (𝟙 E'.D)) = 0
    rw [m.G.map_id, Category.id_comp, Category.comp_id]
    exact E.τ_self 0 e⟩
variable (Q : Poly Φ) (Q' : Poly Φ')
def etaAt (he : m.Fr E E' e) (X : Pt E') : (Cut.P0 Q).obj ((Gpt m E E' e).obj X) ⟶ (Gcut m he).obj ((Cut.P0 Q').obj X) :=
  Cut.adjInv Q ((Gpt m E E' e).obj X) ((Gcut m he).obj ((Cut.P0 Q').obj X)) (m.G.map (Q'.j X.T))
theorem etaAt_j (he : m.Fr E E' e) (X : Pt E') :
    Q.j (m.G.obj X.T) ≫ (etaAt m Q Q' he X).1 = m.G.map (Q'.j X.T) :=
  Cut.adjInv_j Q ((Gpt m E E' e).obj X) ((Gcut m he).obj ((Cut.P0 Q').obj X)) (m.G.map (Q'.j X.T))
theorem etaAt_nat (he : m.Fr E E' e) {X Y : Pt E'} (φ : X.T ⟶ Y.T) :
    Q.j (m.G.obj X.T) ≫ Cut.Pmap (X := (Gpt m E E' e).obj X) (Y := (Gpt m E E' e).obj Y) Q (m.G.map φ) ≫ (etaAt m Q Q' he Y).1 =
      Q.j (m.G.obj X.T) ≫ (etaAt m Q Q' he X).1 ≫ m.G.map (Cut.Pmap (X := X) (Y := Y) Q' φ) := by
  have hP : Q.j (m.G.obj X.T) ≫ Cut.Pmap (X := (Gpt m E E' e).obj X) (Y := (Gpt m E E' e).obj Y) Q (m.G.map φ) =
      m.G.map φ ≫ Q.j (m.G.obj Y.T) := Cut.Pmap_j (X := (Gpt m E E' e).obj X) (Y := (Gpt m E E' e).obj Y) Q (m.G.map φ)
  rw [← Category.assoc, hP, Category.assoc, etaAt_j, ← Category.assoc, etaAt_j, ← m.G.map_comp, ← m.G.map_comp,
    Cut.Pmap_j]
def eta (he : m.Fr E E' e) : Gpt m E E' e ⋙ Cut.P0 Q ⟶ Cut.P0 Q' ⋙ Gcut m he where
  app X := etaAt m Q Q' he X
  naturality {X Y} φ := Cut.truncation_hom_ext Q (etaAt_nat m Q Q' he (X := X) (Y := Y) φ)
def etaH (he : m.Fr E E' e) (X : Pt E') : Q.P (m.G.obj X.T) ⟶ m.G.obj (Q'.P X.T) := ((eta m Q Q' he).app X).1
end Cut
end GlobalTheory.CompanionTheory.LocCmp
namespace GlobalTheory.CompanionTheory.LocCmp
section Tr
variable {R : Type} [CommRing R] {D D' P P' : Type 1} [Category.{0} D] [Category.{0} D'] [Category.{0} P] [Category.{0} P']
  {F : D ⥤ ModuleCat.{0} R} {F' : D' ⥤ ModuleCat.{0} R}
def tr (m₀ : CH.Mor F F' (RingHom.id R)) (L : P ⥤ D) (L' : P' ⥤ D') (K : P' ⥤ P) (η : K ⋙ L ⟶ L' ⋙ m₀.G) :
    CH.Mor (L ⋙ F) (L' ⋙ F') (RingHom.id R) where
  G := K
  τ X := (m₀.τ (L'.obj X)).comp (F.map (η.app X)).hom
  nat {X Y} φ x := by
    change m₀.τ _ ((F.map (η.app Y)).hom ((F.map (L.map (K.map φ))).hom x)) =
      (F'.map (L'.map φ)).hom (m₀.τ _ ((F.map (η.app X)).hom x))
    rw [← m₀.nat]
    refine congrArg (m₀.τ _) ?_
    have h := congrArg (fun f => (F.map f).hom x) (η.naturality φ)
    simp only [Functor.map_comp] at h
    exact h
end Tr
variable {R : Type} [CommRing R] {C C' : Type 1} [Category.{0} C] [Category.{0} C']
  {Φ : PDF R C} {Φ' : PDF R C'} {c : IdF Φ'.A}
def etaU (m : QMor Φ Φ' c) {d : ℕ} (E : Frame Φ d) (E' : Frame Φ' d) (e : E.D ⟶ m.G.obj E'.D) :
    Gpt m E E' e ⋙ Pt.U E ⟶ Pt.U E' ⋙ m.G where
  app X := 𝟙 (m.G.obj X.T)
  naturality {X Y} φ := (Category.comp_id _).trans (Category.id_comp _).symm
def low (m : QMor Φ Φ' c) (B : IdF Φ'.A) (hB : ∀ T, c.S T ≤ B.S T) {d : ℕ} (E : Frame Φ d) (E' : Frame Φ' d)
    (e : E.D ⟶ m.G.obj E'.D) : CH.Mor (Pt.U E ⋙ CH.modF Φ.A) (Pt.U E' ⋙ sq (IdF.top Φ'.A) B) (RingHom.id R) :=
  tr (m.o B hB) (Pt.U E) (Pt.U E') (Gpt m E E' e) (etaU m E E' e)
section Cut
variable (m : QMor Φ Φ' c) (B : IdF Φ'.A) (hB : ∀ T, c.S T ≤ B.S T) {d : ℕ} {E : Frame Φ (d + 1)} {E' : Frame Φ' (d + 1)}
  {e : E.D ⟶ m.G.obj E'.D} (he : m.Fr E E' e) (Q : Poly Φ) (Q' : Poly Φ')
def cutO : CH.Mor (Cut.U E ⋙ CH.modF Φ.A) (Cut.U E' ⋙ sq (IdF.top Φ'.A) B) (RingHom.id R) where
  G := Gcut m he
  τ Y := (m.o B hB).τ Y.T
  nat φ x := (m.o B hB).nat φ.1 x
def mid : CH.Mor (Cut.P0 Q ⋙ Cut.U E ⋙ CH.modF Φ.A) (Cut.P0 Q' ⋙ Cut.U E' ⋙ sq (IdF.top Φ'.A) B) (RingHom.id R) :=
  tr (cutO m B hB he) (Cut.P0 Q) (Cut.P0 Q') (Gpt m E E' e) (eta m Q Q' he)
end Cut
end GlobalTheory.CompanionTheory.LocCmp
namespace GlobalTheory.CompanionTheory.LocCmp
section Base
variable {R : Type} [CommRing R]
end Base
variable {R : Type} [CommRing R] {C C' : Type 1} [Category.{0} C] [Category.{0} C']
  {Φ : PDF R C} {Φ' : PDF R C'} {c : IdF Φ'.A}
end GlobalTheory.CompanionTheory.LocCmp
namespace GlobalTheory.CompanionTheory.LocCmp
variable {R : Type} [CommRing R] {C C' : Type 1} [Category.{0} C] [Category.{0} C']
  {Φ : PDF R C} {Φ' : PDF R C'} {c : IdF Φ'.A}
section Ses
def qE (A : C ⥤ CommAlgCat.{0} R) (T : C) : A.obj T ≃ₗ[R] sqM (IdF.top A) (IdF.bot A) T :=
  LinearEquiv.ofBijective ((toSq (IdF.top A) (IdF.bot A) (fun _ => rfl)).τ T)
    ⟨fun x y h => by
      have h1 : Ideal.Quotient.mk ((IdF.bot A).S T) (show A.obj T from x) = Ideal.Quotient.mk _ (show A.obj T from y) :=
        congrArg Subtype.val h
      have h2 := Ideal.Quotient.eq.1 h1
      exact sub_eq_zero.1 h2,
     fun z => by
      obtain ⟨z, hz⟩ := z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨y, rfl⟩⟩
def jW {d : ℕ} {E : Frame Φ (d + 1)} (Q : Poly Φ) (F : C ⥤ ModuleCat.{0} R) : Pt.U E ⋙ F ⟶ Cut.P0 Q ⋙ Cut.U E ⋙ F :=
  Functor.whiskerRight (Cut.jNat Q) F
end Ses
end GlobalTheory.CompanionTheory.LocCmp
namespace GlobalTheory.CompanionTheory.LocCmp
variable {R : Type} [CommRing R] {C C' : Type 1} [Category.{0} C] [Category.{0} C']
  {Φ : PDF R C} {Φ' : PDF R C'} {c : IdF Φ'.A}
section Comm
variable (m : QMor Φ Φ' c) {d : ℕ} {E : Frame Φ (d + 1)} {E' : Frame Φ' (d + 1)}
  {e : E.D ⟶ m.G.obj E'.D} (he : m.Fr E E' e) (Q : Poly Φ) (Q' : Poly Φ')
end Comm
end GlobalTheory.CompanionTheory.LocCmp
section Final
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
end Final


