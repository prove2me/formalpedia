-- Prove2me | Definitions.hex_ad.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_CupUnitChernKummerLaws
-- name    : Development_EtaleCohomology_EtaleSheaves_CupUnitChernKummerLaws
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:15:38.73763+00:00
-- url     : https://prove2.me/theorems/ad4fb266-2766-5eed-8704-a943052ff45a
-- title:
--   Cup Unit Chern Kummer Laws
-- statement:
--   Definitions and structural lemmas for Cup Unit Chern Kummer Laws, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CupUnitChernKummerLaws.lean

import Definitions.hex_44.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterEEight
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.E.E8
structure Base : Prop where
  (a1 : A1) (a2 : A2) (a3 : A3) (a4 : A4) (a5 : A5) (a6nat : DivisorNaturality) (a6ring : DivisorRingCompatibility) (a6supp : DivisorSupportCondition) (a6add : DivisorAdditivity)
  (a7 : A7) (a8 : A8) (a9 : A9) (a10 : A10) (a11 : A11) (b1 : B1) (b2 : B2) (b3 : B3) (b4 : B4) (b5 : B5) (b7 : B7)
  (c1 : C1) (c2 : C2) (c3 : C3) (c4 : C4) (c5 : C5) (d1 : D1) (d2 : D2) (d3 : D3)
  (e1 : E1) (e2 : E2) (e3 : E3) (e4 : E4) (e6 : E6)
def PD (q : ℕ) (X : Scheme.{0}) (d : ℕ) : Prop :=
  ∃ tr : Ht q (sch.obj X) (2 * d) d ≃+ ZMod q, ∀ (n i : ℤ) (φ : Ht q (sch.obj X) (2 * d - n) (d - i) →+ ZMod q),
    ∃! a : Ht q (sch.obj X) n i, ∀ b, φ b = tr ((cup q a b).cast (by ring) (by ring))
def DimLE {k : Type} [Field k] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k)) (d : ℕ) : Prop :=
  ∀ x : X, @Algebra.trdeg k (X.residueField x) _ _ (Spec.preimage (X.fromSpecResidueField x ≫ p)).hom.toAlgebra ≤ d
def CupUnitChernKummerLaws : Prop := DivisorNaturality ∧ DivisorRingCompatibility ∧ DivisorSupportCondition ∧ DivisorAdditivity
def EtaleSmoothDim : Prop := ∀ (k : Type) [Field k] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k)) (d : ℕ)
  [SmoothOfRelativeDimension d p], DimLE p d
def EtaleCdField : Prop := Base → ∀ (q : ℕ) [NeZero q] (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra k K] (d : ℕ),
  IsUnit (q : k) → Algebra.trdeg k K ≤ d → ∀ n i : ℤ, (d : ℤ) < n → Subsingleton (Ht q (sp K) n i)
def EtaleCdProper : Prop := Base → ∀ (q : ℕ) [NeZero q] (k : Type) [Field k] [IsAlgClosed k], IsUnit (q : k) →
  ∀ {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p] (d : ℕ), DimLE p d →
  ∀ n i : ℤ, 2 * (d : ℤ) < n → Subsingleton (Ht q (sch.obj X) n i)
def EtaleDegZero : Prop := Base → ∀ (q : ℕ) [NeZero q],
  (∀ (X : Scheme.{0}) [IsIntegral X], IsUnit (q : Γ(X, ⊤)) → ∀ c : Ht q (sch.obj X) 0 0, ∃ m : ℤ, c = m • one q (sch.obj X)) ∧
  ∀ (k : Type) [Field k] [IsAlgClosed k], IsUnit (q : k) → ∀ i : ℤ, ∃ (ρ : Ht q (sp k) 0 i) (ρ' : Ht q (sp k) 0 (-i)),
    cup q ρ ρ' = (one q (sp k)).cast (by ring) (by ring)
def EtaleBaseExt : Prop := Base → ∀ (q : ℕ) [NeZero q] (k : Type) [Field k] [IsAlgClosed k], IsUnit (q : k) →
  ∀ {Y : Scheme.{0}} (r : Y ⟶ Spec (CommRingCat.of k)) [IsProper r] [Smooth r] (A : Type) [CommRing A], SH A →
  ∀ (s : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of k)) (i : ℤ), Eqv _ (sch.map (pullback.fst r s)) (tw q i)
def EtaleKunneth : Prop := Base → ∀ (q : ℕ) [NeZero q] (k : Type) [Field k] [IsAlgClosed k], IsUnit (q : k) →
  ∀ {X Y : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k)) (r : Y ⟶ Spec (CommRingCat.of k)) [QuasiCompact p] [QuasiSeparated p]
    [IsProper r] [Smooth r] (S : Type) [Fintype S] (deg : S → ℤ) (j : ℤ) (b : ∀ s, Ht q (sch.obj Y) (deg s) j),
  (∀ m : ℤ, Function.Bijective fun c : {s // deg s = m} → ZMod q =>
    ∑ s : {s // deg s = m}, c s • ((b s.1).cast s.2 rfl : Ht q (sch.obj Y) m j)) →
  ∀ n i : ℤ, Function.Bijective fun a : ∀ s, Ht q (sch.obj X) (n - deg s) i =>
    ∑ s, ((cup q (pull _ (sch.map (pullback.fst p r)) _ _ (a s)) (pull _ (sch.map (pullback.snd p r)) _ _ (b s))).cast
      (by ring) rfl : Ht q (sch.obj (pullback p r)) n (i + j))
def LeafSupp : Prop := Base → ∀ (q : ℕ) [NeZero q] {X Z : Scheme.{0}} [IsNoetherian X] (ι : Z ⟶ X) [IsClosedImmersion ι],
  IsUnit (q : Γ(X, ⊤)) → ∀ U : X.Opens, (U : Set X) = (Set.range ι)ᶜ → ∀ {n m i j : ℤ} (a : Ht q (sch.obj X) n i)
  (b : Ht q (sch.obj X) m j), pull _ (sch.map U.ι) _ _ a = 0 → pull _ (sch.map ι) _ _ b = 0 → cup q a b = 0
def LeafDiag : Prop := Base → ∀ (q : ℕ) [NeZero q] (k : Type) [Field k] [IsAlgClosed k], IsUnit (q : k) →
  ∀ {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p] (d : ℕ) [SmoothOfRelativeDimension d p],
  ∃ δ : Ht q (sch.obj (pullback p p)) (2 * d) d,
    (∀ W : (pullback p p).Opens, (W : Set ↥(pullback p p)) = (Set.range (pullback.diagonal p))ᶜ →
      pull _ (sch.map W.ι) _ _ δ = 0) ∧
    ∀ (x : Spec (CommRingCat.of k) ⟶ X) (hx : x ≫ p = 𝟙 _) (U : X.Opens), (U : Set X) = (Set.range x)ᶜ →
      ∀ c : Ht q (sch.obj X) (2 * d) d, pull _ (sch.map U.ι) _ _ c = 0 →
        ∃ m : ℤ, c = m • pull _ (sch.map (pullback.lift (p ≫ x) (𝟙 X) (by simp [hx]))) _ _ δ
def EtaleExcise : Prop := Base → ∀ (q : ℕ) [NeZero q] {X' X Z : Scheme.{0}} [IsNoetherian X] (f : X' ⟶ X) [IsProper f]
  (ι : Z ⟶ X) [IsClosedImmersion ι], IsUnit (q : Γ(X, ⊤)) → ∀ U : X.Opens, (U : Set X) = (Set.range ι)ᶜ → IsIso (f ∣_ U) →
  ∀ n i : ℤ, Function.Bijective (HK.pull (ZMod q)
    (mappingCone.map ((chains _).map (sch.map (pullback.fst f ι))) ((chains _).map (sch.map ι))
      ((chains _).map (sch.map (pullback.snd f ι))) ((chains _).map (sch.map f))
      (by simp only [← Functor.map_comp, pullback.condition])) (tw q i) n)
def EtalePoint' : Prop := Base → ∀ (q : ℕ) [NeZero q] (k : Type) [Field k] [IsAlgClosed k], IsUnit (q : k) →
  ∀ {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p] (d : ℕ) [SmoothOfRelativeDimension d p],
  ∃ (x : Spec (CommRingCat.of k) ⟶ X) (_ : x ≫ p = 𝟙 _) (U : X.Opens) (c : Ht q (sch.obj X) (2 * d) d),
    (U : Set X) = (Set.range x)ᶜ ∧ pull _ (sch.map U.ι) _ _ c = 0 ∧ addOrderOf c = q
def EtalePrime : Prop := Base → ∀ (q : ℕ), q.Prime → ∀ (k : Type) [Field k] [IsAlgClosed k], IsUnit (q : k) →
  ∀ {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p] (d : ℕ) [SmoothOfRelativeDimension d p],
  PD q X d
def EtaleCoef : Prop := Base → ∀ (q a b : ℕ) [NeZero a] [NeZero b], q = a * b → ∀ E : Spc, Inv q E →
  ∃ (ι : ∀ n i : ℤ, Ht a E n i →+ Ht q E n i) (β : ∀ n i : ℤ, Ht b E n i →+ Ht a E (n + 1) i),
    (∀ n i, Function.Exact (ι n i) (red q b E n i) ∧ Function.Exact (red q b E n i) (β n i) ∧
      Function.Exact (β n i) (ι (n + 1) i)) ∧
    ∀ (n m i j : ℤ), (∀ (x : Ht a E n i) (y : Ht q E m j),
        cup q (ι n i x) y = ι _ _ (cup a x (red q a E m j y))) ∧
      ∀ (y : Ht q E n i) (x : Ht a E m j), cup q y (ι m j x) = ι _ _ (cup a (red q a E n i y) x)
def LeafStep : Prop := Base → ∀ (a b : ℕ) [NeZero a] [NeZero b] (k : Type) [Field k] [IsAlgClosed k], IsUnit ((a * b : ℕ) : k) →
  ∀ {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p] (d : ℕ) [SmoothOfRelativeDimension d p],
  PD a X d → PD b X d → PD (a * b) X d
end LateralTheory.E.E8
end


