-- Prove2me | Definitions.hex_e9.hex_59.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_OffDiagonalContinuationInductive
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_OffDiagonalContinuationInductive
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T10:37:34.74454+00:00
-- url     : https://prove2.me/theorems/e95954af-cb15-539c-8bd9-1608dddf14b9
-- title:
--   Off Diagonal Continuation Inductive
-- statement:
--   Definitions and structural lemmas for Off Diagonal Continuation Inductive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/OffDiagonalContinuationInductive.lean

import Mathlib
import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_b5.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsContPfFive
import Definitions.hex_e0.hex_a7.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyMVPf
import Definitions.hex_ee.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMayerVietorisConnectingExact
import Definitions.hex_11.hex_1e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtalePurityFreeCover
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_3f.hex_65.Thm_LateralTheory_CohomologicalPurity_Thom_HtpyMVPf_sch_pres
import Theorems.hex_e9.hex_fb.Thm_LateralTheory_CohomologicalPurity_Thom_map_comp
import Theorems.hex_c9.hex_c9.Thm_LateralTheory_CohomologicalPurity_off_map
import Theorems.hex_61.hex_32.Thm_LateralTheory_CohomologicalPurity_opnMap_tri
import Theorems.hex_4a.hex_cd.Thm_LateralTheory_CohomologicalPurity_pull_left_comp
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity
namespace UpperTheory.Cb.OffDiagonalContinuation
universe u
structure Sys (J : Type) [SmallCategory J] where
  G : J → Type u
  [g : ∀ j, AddCommGroup (G j)]
  L : Type u
  [l : AddCommGroup L]
  ρ : ∀ {j k : J}, (j ⟶ k) → G j →+ G k
  ι : ∀ j, G j →+ L
  ι_ρ : ∀ {j k : J} (f : j ⟶ k) (y : G j), ι k (ρ f y) = ι j y
  ρ_comp : ∀ {j k l : J} (f : j ⟶ k) (g : k ⟶ l) (y : G j), ρ (f ≫ g) y = ρ g (ρ f y)
attribute [instance] Sys.g Sys.l
variable {J : Type} [SmallCategory J]
def Sys.Surj (S : Sys.{u} J) : Prop := ∀ x : S.L, ∃ j, ∃ y : S.G j, S.ι j y = x
def Sys.Inj (S : Sys.{u} J) : Prop := ∀ j (y : S.G j), S.ι j y = 0 → ∃ (k : J) (f : j ⟶ k), S.ρ f y = 0
structure Sys.Hom (S T : Sys.{u} J) where
  a : ∀ j, S.G j →+ T.G j
  b : S.L →+ T.L
  a_ρ : ∀ {j k : J} (f : j ⟶ k) (y : S.G j), a k (S.ρ f y) = T.ρ f (a j y)
  b_ι : ∀ j (y : S.G j), b (S.ι j y) = T.ι j (a j y)
def Sys.prod (S T : Sys.{u} J) : Sys.{u} J where
  G j := S.G j × T.G j
  L := S.L × T.L
  ρ f := (S.ρ f).prodMap (T.ρ f)
  ι j := (S.ι j).prodMap (T.ι j)
  ι_ρ f y := Prod.ext (S.ι_ρ f y.1) (T.ι_ρ f y.2)
  ρ_comp f g y := Prod.ext (S.ρ_comp f g y.1) (T.ρ_comp f g y.2)
def Sys.Hom.pair {S T T' : Sys.{u} J} (α : S.Hom T) (β : S.Hom T') : S.Hom (T.prod T') where
  a j := (α.a j).prod (β.a j)
  b := α.b.prod β.b
  a_ρ f y := Prod.ext (α.a_ρ f y) (β.a_ρ f y)
  b_ι j y := Prod.ext (α.b_ι j y) (β.b_ι j y)
def Sys.Hom.diff {S T T' : Sys.{u} J} (α : S.Hom T') (β : T.Hom T') : (S.prod T).Hom T' where
  a j := (α.a j).comp (AddMonoidHom.fst _ _) - (β.a j).comp (AddMonoidHom.snd _ _)
  b := α.b.comp (AddMonoidHom.fst _ _) - β.b.comp (AddMonoidHom.snd _ _)
  a_ρ f y := by
    change α.a _ (S.ρ f y.1) - β.a _ (T.ρ f y.2) = T'.ρ f (α.a _ y.1 - β.a _ y.2)
    rw [α.a_ρ, β.a_ρ, map_sub]
  b_ι j y := by
    change α.b (S.ι j y.1) - β.b (T.ι j y.2) = T'.ι j (α.a _ y.1 - β.a _ y.2)
    rw [α.b_ι, β.b_ι, map_sub]
structure Sq {X : Scheme.{0}} (U V W P : X.Opens) : Prop where
  hW : W = U ⊔ V
  hP : P = U ⊓ V
section Sq
variable {X : Scheme.{0}} {U V W P : X.Opens}
theorem Sq.uw (c : Sq U V W P) : U ≤ W := c.hW ▸ le_sup_left
theorem Sq.vw (c : Sq U V W P) : V ≤ W := c.hW ▸ le_sup_right
theorem Sq.pu (c : Sq U V W P) : P ≤ U := c.hP ▸ inf_le_left
theorem Sq.pv (c : Sq U V W P) : P ≤ V := c.hP ▸ inf_le_right
theorem Sq.pb (c : Sq U V W P) : IsPullback (sch.map (X.homOfLE c.pu)) (sch.map (X.homOfLE c.pv))
    (sch.map (X.homOfLE c.uw)) (sch.map (X.homOfLE c.vw)) := by
  obtain ⟨rfl, rfl⟩ := c
  have := Thom.HtpyMVPf.sch_pres
  exact (isPullback_opens_inf_le (X := X) (le_sup_left : U ≤ U ⊔ V) (le_sup_right : V ≤ U ⊔ V)).map sch
end Sq
def res (q : ℕ) (i n : ℤ) {X : Scheme.{0}} {U W : X.Opens} (h : U ≤ W) :
    Ht q (sch.obj W) n i →+ Ht q (sch.obj U) n i := pull _ (sch.map (X.homOfLE h)) (tw q i) n
def rDiff (q : ℕ) (i n : ℤ) {X : Scheme.{0}} {U V W P : X.Opens} (c : Sq U V W P) :
    Ht q (sch.obj U) n i × Ht q (sch.obj V) n i →+ Ht q (sch.obj P) n i :=
  (res q i n c.pu).comp (AddMonoidHom.fst _ _) - (res q i n c.pv).comp (AddMonoidHom.snd _ _)
def rPair (q : ℕ) (i n : ℤ) {X : Scheme.{0}} {U V W P : X.Opens} (c : Sq U V W P) :
    Ht q (sch.obj W) n i →+ Ht q (sch.obj U) n i × Ht q (sch.obj V) n i :=
  (res q i n c.uw).prod (res q i n c.vw)
section ex
variable {q : ℕ} {i n : ℤ} {X : Scheme.{0}} {U V W P : X.Opens} (c : Sq U V W P)
end ex
section sys
variable {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {J : Type} [SmallCategory J]
  (D : J ⥤ CommRingCat.{0}) (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
  (t : D ⟶ (Functor.const J).obj (CommRingCat.of B))
theorem off_le_map {R S : Type} [CommRing R] [CommRing S] (K : Ideal A) (a : A →+* R) (b : A →+* S)
    (c : R →+* S) (e : c.comp a = b) :
    off S (K.map b) ≤ Spec.map (CommRingCat.ofHom c) ⁻¹ᵁ off R (K.map a) := by
  subst e
  rw [← Ideal.map_map]
  exact (off_map c _).le
theorem offD (K : Ideal A) {j k : J} (f : j ⟶ k) : off (D.obj k) (K.map (s.app k).hom) ≤
    Spec.map (D.map f) ⁻¹ᵁ off (D.obj j) (K.map (s.app j).hom) :=
  off_le_map K _ _ (D.map f).hom (by
    have h : s.app j ≫ D.map f = s.app k := by simpa using (s.naturality f).symm
    exact congrArg CommRingCat.Hom.hom h)
theorem offT (he : ∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ) (K : Ideal A) (j : J) :
    off B (K.map φ) ≤ Spec.map (t.app j) ⁻¹ᵁ off (D.obj j) (K.map (s.app j).hom) :=
  off_le_map K _ _ (t.app j).hom (congrArg CommRingCat.Hom.hom (he j))
theorem pull_tri (q : ℕ) (i n : ℤ) {X'' X' X : Scheme.{0}} {g : X'' ⟶ X} (a : X'' ⟶ X') (b : X' ⟶ X) (e : g = a ≫ b)
    {U'' : X''.Opens} {U' : X'.Opens} {U : X.Opens} (h : U'' ≤ g ⁻¹ᵁ U) (h1 : U'' ≤ a ⁻¹ᵁ U') (h2 : U' ≤ b ⁻¹ᵁ U)
    (y : Ht q (sch.obj U) n i) :
    pull _ (opnMap g U'' U h).left (tw q i) n y =
      pull _ (opnMap a U'' U' h1).left (tw q i) n (pull _ (opnMap b U' U h2).left (tw q i) n y) := by
  rw [opnMap_tri a b e U'' U' U h h1 h2]
  exact pull_left_comp q (opnMap a U'' U' h1) (opnMap b U' U h2) n i y
def sysOf (q : ℕ) (i m : ℤ) (he : ∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ) (K : Ideal A) : Sys.{1} J where
  G j := Ht q (sch.obj (off (D.obj j) (K.map (s.app j).hom))) m i
  L := Ht q (sch.obj (off B (K.map φ))) m i
  ρ f := pull _ (opnMap (Spec.map (D.map f)) _ _ (offD D s K f)).left (tw q i) m
  ι j := pull _ (opnMap (Spec.map (t.app j)) _ _ (offT φ D s t he K j)).left (tw q i) m
  ι_ρ {j k} f y := by
    have e : Spec.map (t.app j) = Spec.map (t.app k) ≫ Spec.map (D.map f) := by
      rw [← Spec.map_comp]
      congr 1
      simpa using (t.naturality f).symm
    exact (pull_tri q i m _ _ e (offT φ D s t he K j) (offT φ D s t he K k) (offD D s K f) y).symm
  ρ_comp {j k l} f g y := by
    have e : Spec.map (D.map (f ≫ g)) = Spec.map (D.map g) ≫ Spec.map (D.map f) := by
      rw [← Spec.map_comp, ← Functor.map_comp]
    exact pull_tri q i m _ _ e (offD D s K (f ≫ g)) (offD D s K g) (offD D s K f) y
theorem res_nat (q : ℕ) (i n : ℤ) {X' X : Scheme.{0}} (f : X' ⟶ X) {U' W' : X'.Opens} {U W : X.Opens}
    (h1 : U' ≤ W') (h2 : U ≤ W) (a : W' ≤ f ⁻¹ᵁ W) (b : U' ≤ f ⁻¹ᵁ U) (y : Ht q (sch.obj W) n i) :
    res q i n h1 (pull _ (opnMap f W' W a).left (tw q i) n y) =
      pull _ (opnMap f U' U b).left (tw q i) n (res q i n h2 y) := by
  have e : sch.map (X'.homOfLE h1) ≫ sch.map (f.resLE W W' a) = sch.map (f.resLE U U' b) ≫ sch.map (X.homOfLE h2) := by
    rw [← sch.map_comp, ← sch.map_comp]; congr 1; simp
  have h := congrArg (fun m => pull _ m (tw q i) n y) e
  simp only [pull_comp] at h
  exact h
def resHom (q : ℕ) (i m : ℤ) (he : ∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ) (K K' : Ideal A)
    (hle : ∀ (R : Type) [CommRing R] (ψ : A →+* R), off R (K.map ψ) ≤ off R (K'.map ψ)) :
    (sysOf φ D s t q i m he K').Hom (sysOf φ D s t q i m he K) where
  a j := res q i m (hle _ _)
  b := res q i m (hle _ _)
  a_ρ f y := res_nat q i m _ _ _ _ _ y
  b_ι j y := res_nat q i m _ _ _ _ _ y
end sys
section final
variable {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {J : Type} [SmallCategory J]
  (D : J ⥤ CommRingCat.{0}) (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
  (t : D ⟶ (Functor.const J).obj (CommRingCat.of B))
def dHom (q : ℕ) (i m : ℤ) (he : ∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ) (KU KV KW KP : Ideal A)
    (hsq : ∀ (R : Type) [CommRing R] (ψ : A →+* R),
      Sq (off R (KU.map ψ)) (off R (KV.map ψ)) (off R (KW.map ψ)) (off R (KP.map ψ)))
    (d : ∀ {X : Scheme.{0}} {U V W P : X.Opens}, Sq U V W P → ∀ n : ℤ,
      Ht q (sch.obj P) n i →+ Ht q (sch.obj W) (n + 1) i)
    (nat : ∀ {X' X : Scheme.{0}} (f : X' ⟶ X) {U' V' W' P' : X'.Opens} {U V W P : X.Opens} (c' : Sq U' V' W' P')
      (c : Sq U V W P) (hU : U' ≤ f ⁻¹ᵁ U) (hV : V' ≤ f ⁻¹ᵁ V) (hW : W' ≤ f ⁻¹ᵁ W) (hP : P' ≤ f ⁻¹ᵁ P) (n : ℤ)
      (x : Ht q (sch.obj P) n i),
      pull _ (sch.map (f.resLE W W' hW)) (tw q i) (n + 1) (d c n x) =
        d c' n (pull _ (sch.map (f.resLE P P' hP)) (tw q i) n x)) :
    (sysOf φ D s t q i m he KP).Hom (sysOf φ D s t q i (m + 1) he KW) where
  a j := d (hsq _ _) m
  b := d (hsq _ _) m
  a_ρ f y := (nat (Spec.map (D.map f)) (hsq _ _) (hsq _ _) (offD D s KU f) (offD D s KV f) (offD D s KW f)
    (offD D s KP f) m y).symm
  b_ι j y := (nat (Spec.map (t.app j)) (hsq _ _) (hsq _ _) (offT φ D s t he KU j) (offT φ D s t he KV j)
    (offT φ D s t he KW j) (offT φ D s t he KP j) m y).symm
end final
end UpperTheory.Cb.OffDiagonalContinuation


