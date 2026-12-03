-- Prove2me | Definitions.hex_35.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LiftConnectedOfTrivialUnique
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_LiftConnectedOfTrivialUnique
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T07:45:51.750172+00:00
-- url     : https://prove2.me/theorems/35b6f58c-2b52-578e-9615-1e189fc325da
-- title:
--   Lift Connected Of Trivial Unique
-- statement:
--   Definitions and structural lemmas for Lift Connected Of Trivial Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/LiftConnectedOfTrivialUnique.lean

import Mathlib
import Definitions.hex_c1.hex_cc.Def_Development_AbelianVarietyTheory_Statements_LocalTrivialization_ConnectedSpaceTorus
import Definitions.hex_5b.hex_1e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_WeightBundle
import Definitions.hex_6d.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_NotExistsEvenTwistSymOne
import Definitions.hex_98.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SmoothProjOfFree
import Definitions.hex_e9.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsCPMapCompCancel
import Definitions.hex_09.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EvSurjective
import Definitions.hex_34.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BiTrivTransport
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GeometricallyConnectedOfIsPullbackOfSurjective
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_9f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitOfIsWtZero
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsValueEq
import Definitions.hex_23.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMemCommonChart
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UU GlobalTheory.IndefiniteRowSideFullHecke.CubicalBundleRestrictions
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.TrivDescentCompare
section General
variable {Y Y' : Scheme.{0}} {L : LB Y} {L' : LB Y'} {F : Y' ⟶ Y}
end General
section Restrict
variable {S S' : Scheme.{0}} {f : S' ⟶ S} {G H : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj H] {G' H' : Over S'}
  [GrpObj G'] [IsCommMonObj G'] [GrpObj H'] {F : G'.left ⟶ G.left} {hw : F ≫ G.hom = G'.hom ≫ f}
  {E : H'.left ⟶ H.left} {P : CP G} {P' : CP G'} {w : LB.Iso P'.L.L (P.L.L.pull F)} {i : H ⟶ G} {i' : H' ⟶ G'}
end Restrict
section Lift
variable {S S' : Scheme.{0}} {f : S' ⟶ S} {X : Type} [AddCommGroup X] {G : Over S} [GrpObj G] [IsCommMonObj G]
  {G' : Over S'} [GrpObj G'] [IsCommMonObj G'] {F : G'.left ⟶ G.left} {hw : F ≫ G.hom = G'.hom ≫ f}
  {P : CP G} {P' : CP G'} {w : LB.Iso P'.L.L (P.L.L.pull F)} {i : splitTorus S X ⟶ G} {i' : splitTorus S' X ⟶ G'}
end Lift
section Nil
variable {A : Type} [CommRing A] {J : Ideal A} {X : Type} [AddCommGroup X] {G : Over (Spec (CommRingCat.of A))}
  [GrpObj G] [IsCommMonObj G] {G' : Over (Spec (CommRingCat.of (A ⧸ J)))} [GrpObj G'] [IsCommMonObj G']
  {F : G'.left ⟶ G.left} {hw : F ≫ G.hom = G'.hom ≫ red J} {P : CP G} {P' : CP G'}
  {w : LB.Iso P'.L.L (P.L.L.pull F)} {i : splitTorus _ X ⟶ G} {i' : splitTorus _ X ⟶ G'}
end Nil
section Descent
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {G : Over S} [GrpObj G] [IsCommMonObj G]
end Descent
section Iso
variable {S S' S'' : Scheme.{0}} {G : Over S} {G' : Over S'} {G'' : Over S''} [GrpObj G] [IsCommMonObj G] [GrpObj G']
  [IsCommMonObj G'] [GrpObj G''] [IsCommMonObj G''] {X : Type} [AddCommGroup X]
def IsEvenCubic (G : Over S) [GrpObj G] (u : Γ(G.left, ⊤)ˣ) : Prop :=
  ∀ (T : Over S) (U : (T ⟶ G) → Γ(T.left, ⊤)), (∀ x, U x = x.left.appTop.hom u.val) →
    U 1 = 1 ∧ (∀ x, U x⁻¹ = U x) ∧ ∀ x y v, U (x * y * v) * U x * U y * U v = U (x * y) * U (x * v) * U (y * v)
end Iso
section Endo
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {G : Over S} [GrpObj G] [IsCommMonObj G] {Q : TQ G X} {P : CP G}
end Endo
def CubicUnitOver (S : Scheme.{0}) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (G : Over S) [GrpObj G] [IsCommMonObj G]
    (_ : TQ G X) (u : Γ(G.left, ⊤)ˣ), IsEvenCubic G u → u = 1
def DeltaOver (S : Scheme.{0}) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (G : Over S) [GrpObj G] [IsCommMonObj G]
    (P : CP G) (i : splitTorus S X ⟶ G), IsMonHom i →
    ∀ (s : BiTriv P.c i) (σ : CubTriv P.c i) (T : Over S) (t t' : T ⟶ splitTorus S X) (z : T.left) (J), Good P.L.L z J →
      val σ.s (t * t').left z J = val s.s (lift t (t' ≫ i)).left z J * val σ.s t.left z J * val σ.s t'.left z J
def EquivDescOver (S : Scheme.{0}) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (G : Over S) [GrpObj G] [IsCommMonObj G]
    (Q : TQ G X) (P : CP G) (s : BiTriv P.c Q.i) (σ : CubTriv P.c Q.i), σ.Even →
  ∀ a : LB.Gen (LB.LinComb P.L.L (K := Fin 2)
    ![((fst (splitTorus S X) G ≫ Q.i) * snd (splitTorus S X) G).left, (snd (splitTorus S X) G).left] ![1, -1]), a.IsGen →
  (∀ (T : Over S) (t : T ⟶ splitTorus S X) (x : T ⟶ G) (z : T.left) (J), Good P.L.L z J →
    val a (lift t x).left z J = val s.s (lift t x).left z J * val σ.s t.left z J) →
  (∀ (T : Over S) (t t' : T ⟶ splitTorus S X) (x : T ⟶ G) (z : T.left) (J), Good P.L.L z J →
    val a (lift (t * t') x).left z J = val a (lift t ((t' ≫ Q.i) * x)).left z J * val a (lift t' x).left z J) →
  ∃ (M : LB Q.B.left) (w : LB.Iso P.L.L (M.pull Q.q.left)), M.IsLB ∧ w.IsGen ∧
    ∀ (T : Over S) (t : T ⟶ splitTorus S X) (x : T ⟶ G) (z : T.left) (J) (j : M.ι), Good P.L.L z J →
      Q.q.left (x.left z) ∈ M.U j →
      gw w ((t ≫ Q.i) * x).left z j (J ((t ≫ Q.i) * x).left) * val a (lift t x).left z J = gw w x.left z j (J x.left)
def DescOver (S : Scheme.{0}) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (G : Over S) [GrpObj G] [IsCommMonObj G]
    (Q : TQ G X) (P : CP G), Nonempty (BiTriv P.c Q.i) → (∃ σ : CubTriv P.c Q.i, σ.Even) → Nonempty (Q.Desc P)
def IsoDescOver (S' : Scheme.{0}) : Prop :=
  ∀ (S : Scheme.{0}) (f : S' ⟶ S) (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (G' : Over S') [GrpObj G'] [IsCommMonObj G'] (Q : TQ G' X) (P' : CP G') (D : Q.Desc P')
  (B : Over S) [GrpObj B] [IsCommMonObj B] (M : CP B) (β : Q.B.left ⟶ B.left) (hβ : β ≫ B.hom = Q.B.hom ≫ f) (hw) (w),
  (∀ (T : Over S') (x y : T ⟶ Q.B), toBase hβ (x * y) = toBase hβ x * toBase hβ y) →
  IsCPMap P' M f (Q.q.left ≫ β) hw w → ∃ v, IsCPMap D.M M f β hβ v
def WtExistsOver (S : Scheme.{0}) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (G : Over S) [GrpObj G] [IsCommMonObj G]
    (Q : TQ G X) (χ : X), ∃ (N : LB Q.B.left) (t : LB.Gen (N.pull Q.q.left)), N.IsLB ∧ Q.GenWt N t χ
def WtPresentedOver (S : Scheme.{0}) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (G : Over S) [GrpObj G] [IsCommMonObj G]
    (Q : TQ G X) (χ : X), ∃ N t, IsWtBundle Q χ N t
def BiLiftAlong {A : Type} [CommRing A] (J : Ideal A) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (G : Over (Spec (CommRingCat.of A))) [GrpObj G] [IsCommMonObj G] (Q : TQ G X)
  (G₀ : Over (Spec (CommRingCat.of (A ⧸ J)))) [GrpObj G₀] [IsCommMonObj G₀]
  (F : G₀.left ⟶ G.left) (hw), IsGrpPullback G₀ G (red J) F → ∀ (P : CP G) (P₀ : CP G₀) (w), IsCPMap P₀ P (red J) F hw w →
  ∀ (i₀ : splitTorus _ X ⟶ G₀), IsMonHom i₀ → TorusCompat (red J) F i₀ Q.i →
  Nonempty (BiTriv P₀.c i₀) → Nonempty (BiTriv P.c Q.i)
def CubLiftAlong {A : Type} [CommRing A] (J : Ideal A) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (G : Over (Spec (CommRingCat.of A))) [GrpObj G] [IsCommMonObj G] (Q : TQ G X)
  (G₀ : Over (Spec (CommRingCat.of (A ⧸ J)))) [GrpObj G₀] [IsCommMonObj G₀]
  (F : G₀.left ⟶ G.left) (hw), IsGrpPullback G₀ G (red J) F → ∀ (P : CP G) (P₀ : CP G₀) (w), IsCPMap P₀ P (red J) F hw w →
  ∀ (i₀ : splitTorus _ X ⟶ G₀), IsMonHom i₀ → TorusCompat (red J) F i₀ Q.i →
  Nonempty (BiTriv P.c Q.i) → (∃ σ₀ : CubTriv P₀.c i₀, σ₀.Even) → ∃ σ : CubTriv P.c Q.i, σ.Even
def BiTrivLiftExt {A : Type} [CommRing A] (J : Ideal A) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (G : Over (Spec (CommRingCat.of A))) [GrpObj G] [IsCommMonObj G] (Q : TQ G X)
    (G' : Over (Spec (CommRingCat.of (A ⧸ J)))) [GrpObj G'] [IsCommMonObj G']
    (F : G'.left ⟶ G.left) (hF : IsPullback F G'.hom G.hom (red J))
    (i' : splitTorus _ X ⟶ G'), IsMonHom i' → TorusCompat (red J) F i' Q.i →
    ∀ (P : CP G) (P' : CP G') (w : LB.Iso P'.L.L (P.L.L.pull F)), IsCPMap P' P (red J) F hF.w w →
    ∀ s' : BiTriv P'.c i', ∃! s : BiTriv P.c Q.i, BiRestricts (red J) w s s'
def EvenTrivLiftExt {A : Type} [CommRing A] (J : Ideal A) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (G : Over (Spec (CommRingCat.of A))) [GrpObj G] [IsCommMonObj G] (Q : TQ G X)
    (G' : Over (Spec (CommRingCat.of (A ⧸ J)))) [GrpObj G'] [IsCommMonObj G']
    (F : G'.left ⟶ G.left) (hF : IsPullback F G'.hom G.hom (red J))
    (i' : splitTorus _ X ⟶ G'), IsMonHom i' → TorusCompat (red J) F i' Q.i →
    ∀ (P : CP G) (P' : CP G') (w : LB.Iso P'.L.L (P.L.L.pull F)), IsCPMap P' P (red J) F hF.w w →
    ∀ σ' : CubTriv P'.c i', σ'.Even →
      ∃ σ : CubTriv P.c Q.i, σ.Even ∧ CubRestricts (red J) w σ σ' ∧
        ∀ τ : CubTriv P.c Q.i, CubRestricts (red J) w τ σ' → τ = σ
def BiTrivExistsSym (S : Scheme.{0}) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (G : Over S) [GrpObj G] [IsCommMonObj G]
    (Q : TQ G X) (P : CP G), Nonempty (BiTriv P.c Q.i)
section Clauses
variable {S : Scheme.{0}}
end Clauses
structure FirstOver (S : Scheme.{0}) : Prop where
  cubic : CubicUnitOver S
  biUniq : BiTrivUniqueOver S
  delta : DeltaOver S
  evenUniq : EvenTrivUniqueOver S
  equivDesc : EquivDescOver S
  desc : DescOver S
  isoDesc : IsoDescOver S
  wt : WtExistsOver S
structure TrivializationOver (S : Scheme.{0}) : Prop where
  biUniq : BiTrivUniqueOver S
  bimul : BimulTrivialOver S
  evenUniq : EvenTrivUniqueOver S
  descExists : DescExistsOver S
  descUnique : DescUniqueOver S
  descAdj : DescAdjOver S
  descDiag : DescDiagOver S
  wt : WtPresentedOver S
section Along
variable {A : Type} [CommRing A] {J : Ideal A}
end Along
def IsThickPoint (A : Type) [CommRing A] : Prop := ∃ _ : IsLocalRing A, IsNilpotent (IsLocalRing.maximalIdeal A)
example (k : Type) [Field k] : IsThickPoint k := ⟨inferInstance, 1, by rw [pow_one]; exact IsLocalRing.maximalIdeal_eq_bot⟩
structure FirstCore : Prop where
  field : ∀ (k : Type) [Field k], BiTrivExistsOver (Spec (CommRingCat.of k))
  base : ∀ (A : Type) [CommRing A], IsThickPoint A → FirstOver (Spec (CommRingCat.of A))
  biLift : ∀ (A : Type) [CommRing A] (J : Ideal A), IsThickPoint A → IsNilpotent J → BiLiftAlong J
  cubLift : ∀ (A : Type) [CommRing A] (J : Ideal A), IsThickPoint A → IsNilpotent J → CubLiftAlong J
structure TrivializationThickPoints : Prop where
  field : ∀ (k : Type) [Field k], BiTrivExistsOver (Spec (CommRingCat.of k))
  thick : ∀ (A : Type) [CommRing A], IsThickPoint A → BiTrivExistsSym (Spec (CommRingCat.of A))
  base : ∀ (A : Type) [CommRing A], IsThickPoint A → TrivializationOver (Spec (CommRingCat.of A))
  biLift : ∀ (A : Type) [CommRing A] (J : Ideal A), IsThickPoint A → IsNilpotent J → BiTrivLiftExt J
  evenLift : ∀ (A : Type) [CommRing A] (J : Ideal A), IsThickPoint A → IsNilpotent J → EvenTrivLiftExt J
  restricts : ∀ (A : Type) [CommRing A] (J : Ideal A), IsThickPoint A → IsNilpotent J → DescRestrictsAlong J
def First : Prop := CubicUnitSt ∧ BiTrivUniqSt ∧ BiTrivFieldSt ∧ BiTrivLiftSt ∧ CubTrivLiftSt ∧ CubTrivDeltaSt ∧
  EquivDescSt ∧ DescSt ∧ IsoDescSt ∧ WtBundleSt
section Diag
open GlobalTheory.PairingLevels
variable {S : Scheme.{0}} {G : Over S} {Y : Over S} {L : LB G.left}
variable [GrpObj G] [IsCommMonObj G] {H : Over S} [GrpObj H] [IsCommMonObj H]
end Diag
section Invariant
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {G : Over S} [GrpObj G] [IsCommMonObj G]
end Invariant
section Torus
open GlobalTheory.PairingLevels
variable {S : Scheme.{0}} {G H : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj H] [IsCommMonObj H]
end Torus
def IsBase (A : Type) [CommRing A] : Prop :=
  ConnectedSpace (Spec (CommRingCat.of A)) ∧ ∃ J : Ideal A, IsNilpotent J ∧ IsReduced (A ⧸ J)
example (A : Type) [CommRing A] [IsDomain A] : IsBase A :=
  ⟨inferInstance, ⊥, IsNilpotent.zero, isReduced_of_injective _ (RingEquiv.quotientBot A).injective⟩
def EquivDescFull (S : Scheme.{0}) : Prop := ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (G : Over S) [GrpObj G] (Q : TQ G X) (L : LB G.left), L.IsLB →
  ∀ a : LB.Gen (LB.LinComb L (K := Fin 2)
    ![((fst (splitTorus S X) G ≫ Q.i) * snd (splitTorus S X) G).left, (snd (splitTorus S X) G).left] ![1, -1]), a.IsGen →
  (∀ (T : Over S) (t t' : T ⟶ splitTorus S X) (x : T ⟶ G) (z : T.left) (J), Good L z J →
    val a (lift (t * t') x).left z J = val a (lift t ((t' ≫ Q.i) * x)).left z J * val a (lift t' x).left z J) →
  ∃ (M : LB Q.B.left) (w : LB.Iso L (M.pull Q.q.left)), M.IsLB ∧ w.IsGen ∧
    ∀ (T : Over S) (t : T ⟶ splitTorus S X) (x : T ⟶ G) (z : T.left) (J) (j : M.ι), Good L z J →
      Q.q.left (x.left z) ∈ M.U j →
      gw w ((t ≫ Q.i) * x).left z j (J ((t ≫ Q.i) * x).left) * val a (lift t x).left z J = gw w x.left z j (J x.left)
def WtFullOver (S : Scheme.{0}) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (G : Over S) [GrpObj G] [IsCommMonObj G]
    (Q : TQ G X) (χ : X), ∃ (N : LB Q.B.left) (t : LB.Gen (N.pull Q.q.left)), N.IsLB ∧ Q.GenWt N t χ ∧
      ∃ u : LB.Gen (abelian₂ Q.B N), u.IsGen
def LamTrivialOver (S : Scheme.{0}) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (G : Over S) [GrpObj G] [IsCommMonObj G]
    (Q : TQ G X) (χ : X) (N : LB Q.B.left) (t : LB.Gen (N.pull Q.q.left)), N.IsLB → Q.GenWt N t χ →
      ∃ u : LB.Gen (abelian₂ Q.B N), u.IsGen
def CubLiftFull {A : Type} [CommRing A] (J : Ideal A) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (G : Over (Spec (CommRingCat.of A))) [GrpObj G] [IsCommMonObj G]
  (G₀ : Over (Spec (CommRingCat.of (A ⧸ J)))) [GrpObj G₀] [IsCommMonObj G₀]
  (F : G₀.left ⟶ G.left) (hw), IsGrpPullback G₀ G (red J) F → ∀ (P : CP G) (P₀ : CP G₀) (w), IsCPMap P₀ P (red J) F hw w →
  ∀ (i : splitTorus _ X ⟶ G) (i₀ : splitTorus _ X ⟶ G₀), IsMonHom i → IsMonHom i₀ → TorusCompat (red J) F i₀ i →
  Nonempty (BiTriv P.c i) → (∃ σ₀ : CubTriv P₀.c i₀, σ₀.Even) → ∃ σ : CubTriv P.c i, σ.Even
section MoreClauses
variable {S : Scheme.{0}}
end MoreClauses
structure FirstOn : Prop where
  cubicUnit : ∀ (A : Type) [CommRing A], IsBase A → CubicUnitOver (Spec (CommRingCat.of A))
  biTrivUniq : ∀ (A : Type) [CommRing A], IsBase A → BiTrivUniqueOver (Spec (CommRingCat.of A))
  biTrivField : ∀ (k : Type) [Field k], BiTrivExistsOver (Spec (CommRingCat.of k))
  biTrivLift : ∀ (A : Type) [CommRing A] (J : Ideal A), IsBase A → IsNilpotent J → BiLiftAlong J
  cubTrivLift : ∀ (A : Type) [CommRing A] [IsLocalRing A] (J : Ideal A), IsBase A → IsNilpotent J → CubLiftFull J
  cubTrivDelta : ∀ (A : Type) [CommRing A], IsBase A →
    DeltaOver (Spec (CommRingCat.of A)) ∧ EvenTrivUniqueOver (Spec (CommRingCat.of A))
  equivDesc : ∀ (A : Type) [CommRing A], IsBase A → EquivDescFull (Spec (CommRingCat.of A))
  desc : ∀ (A : Type) [CommRing A], IsBase A → DescOver (Spec (CommRingCat.of A))
  isoDesc : ∀ (A : Type) [CommRing A], IsBase A → IsoDescOver (Spec (CommRingCat.of A))
  wtBundle : ∀ (A : Type) [CommRing A] [IsLocalRing A], IsBase A → WtFullOver (Spec (CommRingCat.of A))
structure TrivializationClauses : Prop where
  biTriv_exists_field : ∀ (k : Type) [Field k], BiTrivExistsOver (Spec (CommRingCat.of k))
  biTriv_exists_thick : ∀ (A : Type) [CommRing A] [IsLocalRing A], IsNilpotent (IsLocalRing.maximalIdeal A) →
    BiTrivExistsOver (Spec (CommRingCat.of A))
  biTriv_unique : ∀ (A : Type) [CommRing A], IsBase A → BiTrivUniqueOver (Spec (CommRingCat.of A))
  biTriv_lift : ∀ (A : Type) [CommRing A] (J : Ideal A), IsBase A → IsNilpotent J → BiTrivLiftExt J
  bimul_trivial : ∀ (A : Type) [CommRing A], IsBase A → BimulTrivialOver (Spec (CommRingCat.of A))
  evenTriv_lift : ∀ (A : Type) [CommRing A] [IsLocalRing A] (J : Ideal A), IsBase A → IsNilpotent J →
    EvenTrivLiftAlong J
  evenTriv_unique : ∀ (A : Type) [CommRing A], IsBase A → EvenTrivUniqueOver (Spec (CommRingCat.of A))
  even_defect : ∀ (A : Type) [CommRing A] [IsLocalRing A], IsNilpotent (IsLocalRing.maximalIdeal A) →
    EvenDefectOver (Spec (CommRingCat.of A))
  end_preserves : ∀ (A : Type) [CommRing A], IsBase A → EndPreservesTorusOver (Spec (CommRingCat.of A))
  diag_triv : ∀ (A : Type) [CommRing A], IsBase A → DiagTrivOver (Spec (CommRingCat.of A))
  desc_exists : ∀ (A : Type) [CommRing A], IsBase A → DescExistsOver (Spec (CommRingCat.of A))
  desc_unique : ∀ (A : Type) [CommRing A], IsBase A → DescUniqueOver (Spec (CommRingCat.of A))
  equivDesc_unique : ∀ (A : Type) [CommRing A], IsBase A → EquivDescUniqueOver (Spec (CommRingCat.of A))
  desc_restricts : ∀ (A : Type) [CommRing A] (J : Ideal A), IsBase A → IsNilpotent J → DescRestrictsAlong J
  desc_adj : ∀ (A : Type) [CommRing A], IsBase A → DescAdjOver (Spec (CommRingCat.of A))
  desc_diag : ∀ (A : Type) [CommRing A], IsBase A → DescDiagOver (Spec (CommRingCat.of A))
  wtBundle : ∀ (A : Type) [CommRing A] [IsLocalRing A], IsBase A → WtBundleOver (Spec (CommRingCat.of A))
structure FirstShared : Prop where
  cubicUnit : ∀ (A : Type) [CommRing A], IsBase A → CubicUnitOver (Spec (CommRingCat.of A))
  biTrivUniq : ∀ (A : Type) [CommRing A], IsBase A → BiTrivUniqueOver (Spec (CommRingCat.of A))
  biTrivField : ∀ (k : Type) [Field k], BiTrivExistsOver (Spec (CommRingCat.of k))
  biTrivLift : ∀ (A : Type) [CommRing A] (J : Ideal A), IsBase A → IsNilpotent J → BiLiftAlong J
  cubTrivLift : ∀ (A : Type) [CommRing A] [IsLocalRing A] (J : Ideal A), IsBase A → IsNilpotent J → CubLiftFull J
  cubTrivDelta : ∀ (A : Type) [CommRing A], IsBase A →
    DeltaOver (Spec (CommRingCat.of A)) ∧ EvenTrivUniqueOver (Spec (CommRingCat.of A))
  equivDesc : ∀ (A : Type) [CommRing A], IsBase A → EquivDescOver (Spec (CommRingCat.of A))
  desc : ∀ (A : Type) [CommRing A], IsBase A → DescOver (Spec (CommRingCat.of A))
  isoDesc : ∀ (A : Type) [CommRing A], IsBase A → IsoDescOver (Spec (CommRingCat.of A))
  wtBundle : ∀ (A : Type) [CommRing A] [IsLocalRing A], IsBase A → WtExistsOver (Spec (CommRingCat.of A))
structure Shared : Prop where
  biTriv_exists_field : ∀ (k : Type) [Field k], BiTrivExistsOver (Spec (CommRingCat.of k))
  biTriv_exists_thick : ∀ (A : Type) [CommRing A] [IsLocalRing A], IsNilpotent (IsLocalRing.maximalIdeal A) →
    BiTrivExistsSym (Spec (CommRingCat.of A))
  biTriv_unique : ∀ (A : Type) [CommRing A], IsBase A → BiTrivUniqueOver (Spec (CommRingCat.of A))
  biTriv_lift : ∀ (A : Type) [CommRing A] (J : Ideal A), IsBase A → IsNilpotent J → BiTrivLiftExt J
  bimul_trivial : ∀ (A : Type) [CommRing A], IsBase A → BimulTrivialOver (Spec (CommRingCat.of A))
  evenTriv_lift : ∀ (A : Type) [CommRing A] [IsLocalRing A] (J : Ideal A), IsBase A → IsNilpotent J →
    EvenTrivLiftAlong J
  evenTriv_unique : ∀ (A : Type) [CommRing A], IsBase A → EvenTrivUniqueOver (Spec (CommRingCat.of A))
  diag_triv : ∀ (A : Type) [CommRing A], IsBase A → DiagTrivOver (Spec (CommRingCat.of A))
  desc_exists : ∀ (A : Type) [CommRing A], IsBase A → DescExistsOver (Spec (CommRingCat.of A))
  desc_unique : ∀ (A : Type) [CommRing A], IsBase A → DescUniqueOver (Spec (CommRingCat.of A))
  equivDesc_unique : ∀ (A : Type) [CommRing A], IsBase A → EquivDescUniqueOver (Spec (CommRingCat.of A))
  desc_restricts : ∀ (A : Type) [CommRing A] (J : Ideal A), IsBase A → IsNilpotent J → DescRestrictsAlong J
  desc_adj : ∀ (A : Type) [CommRing A], IsBase A → DescAdjOver (Spec (CommRingCat.of A))
  desc_diag : ∀ (A : Type) [CommRing A], IsBase A → DescDiagOver (Spec (CommRingCat.of A))
  wtBundle : ∀ (A : Type) [CommRing A] [IsLocalRing A], IsBase A → WtBundleOver (Spec (CommRingCat.of A))
structure FirstOnly : Prop where
  equivDesc : ∀ (A : Type) [CommRing A], IsBase A → EquivDescFull (Spec (CommRingCat.of A))
  lam : ∀ (A : Type) [CommRing A] [IsLocalRing A], IsBase A → LamTrivialOver (Spec (CommRingCat.of A))
structure TorusPreservingClauses : Prop where
  end_preserves : ∀ (A : Type) [CommRing A], IsBase A → EndPreservesTorusOver (Spec (CommRingCat.of A))
  even_defect : ∀ (A : Type) [CommRing A] [IsLocalRing A], IsNilpotent (IsLocalRing.maximalIdeal A) →
    EvenDefectOver (Spec (CommRingCat.of A))
  biTriv_exists_thick : ∀ (A : Type) [CommRing A] [IsLocalRing A], IsNilpotent (IsLocalRing.maximalIdeal A) →
    BiTrivExistsOver (Spec (CommRingCat.of A))
def FirstLiftWide : Prop := ∀ (A : Type) [CommRing A] (J : Ideal A), IsNilpotent J → ∀ (X : Type)
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (G : Over (Spec (CommRingCat.of A))) [GrpObj G]
    [IsCommMonObj G] (G₀ : Over (Spec (CommRingCat.of (A ⧸ J)))) [GrpObj G₀] [IsCommMonObj G₀] (F : G₀.left ⟶ G.left)
    (hw), IsGrpPullback G₀ G (red J) F → ∀ (P : CP G) (P₀ : CP G₀) (w), IsCPMap P₀ P (red J) F hw w →
    ∀ (i : splitTorus _ X ⟶ G) (i₀ : splitTorus _ X ⟶ G₀), IsMonHom i → IsMonHom i₀ → TorusCompat (red J) F i₀ i →
      (Nonempty (BiTriv P₀.c i₀) → Nonempty (BiTriv P.c i)) ∧
      ((∃ σ₀ : CubTriv P₀.c i₀, σ₀.Even) → ∃ σ : CubTriv P.c i, σ.Even)
def TrivializationLiftConnected : Prop := ∀ (A : Type) [CommRing A] (J : Ideal A), IsNilpotent J →
  ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (G : Over (Spec (CommRingCat.of A))) [GrpObj G] [IsCommMonObj G]
    (G' : Over (Spec (CommRingCat.of (A ⧸ J)))) [GrpObj G'] [IsCommMonObj G'] [ConnectedSpace G'.left]
    (F : G'.left ⟶ G.left) (hF : IsPullback F G'.hom G.hom (red J))
    (i : splitTorus _ X ⟶ G) (i' : splitTorus _ X ⟶ G'), IsMonHom i → IsMonHom i' → TorusCompat (red J) F i' i →
    ∀ (P : CP G) (P' : CP G') (w : LB.Iso P'.L.L (P.L.L.pull F)), IsCPMap P' P (red J) F hF.w w →
    ∀ s' : BiTriv P'.c i', ∃! s : BiTriv P.c i, BiRestricts (red J) w s s'
end GlobalTheory.TrivDescentCompare
end


