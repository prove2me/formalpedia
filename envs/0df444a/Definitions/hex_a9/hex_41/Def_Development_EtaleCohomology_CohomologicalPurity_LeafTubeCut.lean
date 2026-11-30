-- Prove2me | Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:29:02.024205+00:00
-- url     : https://prove2.me/theorems/a941f0aa-1219-5e4e-9a85-dfd1a370418e
-- title:
--   Leaf Tube Cut
-- statement:
--   Definitions and structural lemmas for Leaf Tube Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTubeCut.lean

import Definitions.hex_31.hex_b3.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCutHoc
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
namespace LateralTheory.CohomologicalPurity.TubeCut
def Good {d : ℕ} (P : SP d) (V : P.X.affineOpens) : Prop :=
  (P.ι.ker.ideal V).FG ∧ Chart d Γ(P.X, V.1) (P.ι.ker.ideal V)
structure Sys {d : ℕ} (P : SP d) where
  J : Type
  [ord : Preorder J]
  V : J → P.X.affineOpens
  mono : ∀ {j k}, j ≤ k → V j ≤ V k
  good : ∀ j, Good P (V j)
  cov : ∀ x : P.X, ∃ j, x ∈ (V j).1
  dir : ∀ (x : P.X) j k, x ∈ (V j).1 → x ∈ (V k).1 → ∃ l, l ≤ j ∧ l ≤ k ∧ x ∈ (V l).1
attribute [instance] Sys.ord
def Sys.all (hC : LeafChart) {d : ℕ} (P : SP d) : Sys P where
  J := {V : P.X.affineOpens // Good P V}
  V j := j.1
  mono h := h
  good j := j.2
  cov x := by
    obtain ⟨V, h, -, g⟩ := hC d P x ⊤ trivial
    exact ⟨⟨V, g⟩, h⟩
  dir x j k hj hk := by
    obtain ⟨V, h, l, g⟩ := hC d P x (j.1.1 ⊓ k.1.1) ⟨hj, hk⟩
    exact ⟨⟨V, g⟩, l.trans inf_le_left, l.trans inf_le_right, h⟩
variable {d : ℕ}
abbrev eta (H : Hens) (P : SP d) (V : P.X.affineOpens) : Γ(P.X, V.1) →+* H.obj Γ(P.X, V.1) (P.ι.ker.ideal V) := H.η _ _
abbrev hensTo (H : Hens) (P : SP d) (V : P.X.affineOpens) : Spec (H.obj Γ(P.X, V.1) (P.ι.ker.ideal V)) ⟶ P.X :=
  Spec.map (CommRingCat.ofHom (eta H P V)) ≫ V.2.fromSpec
def Sys.aff {P : SP d} (S : Sys P) : S.J ⥤ Scheme.{0} where
  obj j := Spec Γ(P.X, (S.V j).1)
  map f := Spec.map (P.X.presheaf.map (homOfLE (S.mono f.le)).op)
  map_id j := by rw [← Spec.map_id, ← P.X.presheaf.map_id]; rfl
  map_comp f g := by rw [← Spec.map_comp, ← P.X.presheaf.map_comp]; rfl
def Sys.hen {P : SP d} (S : Sys P) (H : Hens) : S.J ⥤ Scheme.{0} where
  obj j := Spec (H.obj Γ(P.X, (S.V j).1) (P.ι.ker.ideal (S.V j)))
  map f := Spec.map (CommRingCat.ofHom (H.map _ (P.ι.ker.ideal_le_comap_ideal (S.mono f.le))))
  map_id j := by
    have e : (P.X.presheaf.map (homOfLE (le_refl (S.V j).1)).op).hom = RingHom.id Γ(P.X, (S.V j).1) :=
      (congrArg CommRingCat.Hom.hom (P.X.presheaf.map_id (op (S.V j).1))).trans (CommRingCat.hom_id)
    have k : ∀ φ h, φ = RingHom.id _ → H.map (I := P.ι.ker.ideal (S.V j)) (J := P.ι.ker.ideal (S.V j)) φ h = RingHom.id _ := by
      rintro _ h rfl; exact H.map_id _ _ h
    exact (congrArg (fun φ => Spec.map (CommRingCat.ofHom φ)) (k _ _ e)).trans (Spec.map_id _)
  map_comp {i j k} f g := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← H.map_comp _ _ _ _ (fun x hx =>
      P.ι.ker.ideal_le_comap_ideal (S.mono f.le) (P.ι.ker.ideal_le_comap_ideal (S.mono g.le) hx))]
    congr 3
    rw [← CommRingCat.hom_comp, ← P.X.presheaf.map_comp]; rfl
def Sys.toAff {P : SP d} (S : Sys P) (H : Hens) : S.hen H ⟶ S.aff where
  app j := Spec.map (CommRingCat.ofHom (eta H P (S.V j)))
  naturality j k f := by
    dsimp only [Sys.hen, Sys.aff]
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, H.map_η]; rfl
theorem Sys.cocHen {P : SP d} (S : Sys P) (H : Hens) :
    Coc (S.hen H ⋙ yoneda) fun j => yoneda.map (hensTo H P (S.V j)) := fun j k f =>
  (yoneda.map_comp _ _).symm.trans (congrArg yoneda.map (by
    have h := (S.toAff H).naturality f
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (S.V k).2.fromSpec) h).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((S.V k).2.map_fromSpec (S.V j).2 (homOfLE (S.mono f.le)).op))))))
abbrev Sys.E {P : SP d} (S : Sys P) (H : Hens) : Spc := hoc (S.hen H ⋙ yoneda)
abbrev Sys.π {P : SP d} (S : Sys P) (H : Hens) : S.E H ⟶ sch.obj P.X := aug _ (S.cocHen H)
def LeafQuot : Prop := ∀ (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B) (I : Ideal A), IndNbhd φ I →
  Function.Bijective (Ideal.quotientMap (I.map φ) φ Ideal.le_comap_map)
def LeafZ : Prop := ∀ (X Z : Scheme.{0}) (ι : Z ⟶ X) [IsClosedImmersion ι] (V : X.affineOpens) (B : Type) [CommRing B]
  (φ : Γ(X, V.1) →+* B),
  (∃ z, IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((ι.ker.ideal V).map φ)))) z
    (Spec.map (CommRingCat.ofHom φ) ≫ V.2.fromSpec) ι) ∧
  ∀ U : X.Opens, (U : Set X) = (Set.range ι)ᶜ →
    off B ((ι.ker.ideal V).map φ) = (Spec.map (CommRingCat.ofHom φ) ≫ V.2.fromSpec) ⁻¹ᵁ U
def LeafAbv : Prop := ∀ (Y X : Scheme.{0}) (w : Y ⟶ X) (U' : Y.Opens) (U : X.Opens) (h : U' = w ⁻¹ᵁ U),
  ∃ e : opn U' ≅ abv U (sch.map w), e.hom.right = 𝟙 (sch.obj Y) ∧ e.hom ≫ abvMap U (sch.map w) = opnMap w U' U h.le
def LeafLocFst : Prop := E1 → ∀ (H : Hens) (d : ℕ) (P : SP d) (V : P.X.affineOpens) (q : ℕ), IsUnit (q : Γ(P.X, ⊤)) → ∀ i,
  Eqv _ (pullback.fst (sch.map (hensTo H P V)) (sch.map P.ι)) (tw q i)
def LeafLocIso : Prop := ∀ (H : Hens) (d : ℕ) (P : SP d) (V : P.X.affineOpens) h,
  IsIso (pbRel (sch.map P.ι) (sch.map (Spec.map (CommRingCat.ofHom (eta H P V)))) (sch.map (hensTo H P V))
    (sch.map V.2.fromSpec) h)
def LeafLocHen : Prop := Hyp → ∀ (H : Hens) (d : ℕ) (P : SP d) (V : P.X.affineOpens) (q : ℕ), IsUnit (q : Γ(P.X, ⊤)) →
  (P.ι.ker.ideal V).FG → ∀ h, Exc q (abvRel P.U (sch.map (Spec.map (CommRingCat.ofHom (eta H P V)))) (sch.map (hensTo H P V))
    (sch.map V.2.fromSpec) h)
def LeafPrdAff : Prop := Hyp → ∀ (d q : ℕ) [NeZero q] (R B C : Type) [CommRing R] [CommRing B] [CommRing C]
  (ψ : MvPolynomial (Fin d) R →+* B) (η : B →+* C), IsUnit (q : R) →
  Nbhd ψ (Ideal.span (Set.range MvPolynomial.X)) → ∀ (I : Ideal B) (K : Ideal C), IndNbhd η I → K = I.map η → HenselianRing C K →
  ∀ (_ : Ideal.span (Set.range fun j => ψ (MvPolynomial.X j)) = I) hy (n i : ℤ),
  Function.Bijective fun a : Ht q (sp C) n i =>
    Hs.act q (P := opn (off C K)) a (thom d q C K (fun j => η (ψ (MvPolynomial.X j))) hy)
def LeafPrdRing : Prop := Hyp → ∀ (H : Hens) (d q : ℕ) [NeZero q] (A : Type) [CommRing A] (I : Ideal A), IsUnit (q : A) → I.FG →
  Chart d A I → ∀ c : Hs q (opn (off A I)) (2 * d) d,
  (∀ (B : Type) [CommRing B] (φ : A →+* B) (x : Fin d → B) hx h, φ.Etale →
    Hs.pull q (opnMap (Spec.map (CommRingCat.ofHom φ)) (off B (I.map φ)) (off A I) h) _ _ c = thom d q B (I.map φ) x hx) →
  ∀ h (n i : ℤ), Function.Bijective fun a : Ht q (sp (H.obj A I)) n i =>
    Hs.act q (P := opn (off (H.obj A I) (I.map (H.η A I)))) a
      (Hs.pull q (opnMap (Spec.map (CommRingCat.ofHom (H.η A I))) (off _ (I.map (H.η A I))) (off A I) h) _ _ c)
def LeafLocPrd : Prop := Hyp → ∀ (H : Hens) (d : ℕ) (P : SP d) (V : P.X.affineOpens) (q : ℕ) [NeZero q],
  IsUnit (q : Γ(P.X, ⊤)) → Good P V → Prd q P.U (sch.map (hensTo H P V)) (fcl d q P)
def LeafRefine : Prop := ∀ (hC : LeafChart) (H : Hens) (d : ℕ) (P' P : SP d) (φ : P'.Hom P),
  ∃ (S' : Sys P') (a : S'.E H ⟶ (Sys.all hC P').E H) (b : S'.E H ⟶ (Sys.all hC P).E H),
    a ≫ (Sys.all hC P').π H = S'.π H ∧ b ≫ (Sys.all hC P).π H = S'.π H ≫ sch.map φ.f
end LateralTheory.CohomologicalPurity.TubeCut


