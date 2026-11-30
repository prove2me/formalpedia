-- Prove2me | Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
-- name    : Development_EtaleCohomology_KummerTheory_BockCut
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:23:50.159781+00:00
-- url     : https://prove2.me/theorems/2bb263e3-8895-57f2-947b-cedcaa7be2b2
-- title:
--   Bock Cut
-- statement:
--   Definitions and structural lemmas for Bock Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/BockCut.lean

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_60.hex_f6.Def_Development_EtaleCohomology_TateTwists_PrimitiveRootsOfUnityBasicIdentities
import Definitions.hex_44.hex_8c.Def_Development_EtaleCohomology_TateTwists_EtalePrimitiveRootsExistLocally
import Definitions.hex_e2.hex_31.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistSectionsLocallyGenerated
import Definitions.hex_c4.hex_5d.Def_Development_EtaleCohomology_TateTwists_EtaleSheafMonoEpiSectionCriteria
import Definitions.hex_3a.hex_d2.Def_Development_EtaleCohomology_TateTwists_EtaleSheafShortComplexExactIffLocallyLifts
import Definitions.hex_e3.hex_72.Def_Development_EtaleCohomology_TateTwists_EtaleLocalPropertyBasicClosure
import Definitions.hex_98.hex_a5.Def_Development_EtaleCohomology_TateTwists_EtaleInjectiveResolutionBasicProperties
import Definitions.hex_43.hex_7d.Def_Development_EtaleCohomology_TateTwists_EtaleKInjectiveHomExtendsAlongQuasiIso
import Definitions.hex_bb.hex_78.Def_Development_EtaleCohomology_TateTwists_EtaleCochainSemilinearMapOnClasses
import Definitions.hex_2c.hex_09.Def_Development_EtaleCohomology_TateTwists_EtaleCochainSemilinearMapCompCompatible
import Definitions.hex_ca.hex_1e.Def_Development_EtaleCohomology_TateTwists_EtaleRootsOfUnityReductionMapGenerator
import Definitions.hex_ae.hex_fe.Def_Development_EtaleCohomology_TateTwists_EtaleRestrictScalarsResolutionCompatible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.KummerTheory.BockCut
abbrev TZ (q : ℕ) (i : ℤ) : Shv ℤ := (restr (Int.castRingHom (ZMod q))).obj (tw q i)
def genZ {q : ℕ} (i : ℤ) {U : Scheme.{0}} (ζ : Prim q Γ(U, ⊤)) : Sec (TZ q i) U := twGen i ζ
def IsRed (Q q : ℕ) (i : ℤ) (π : TZ Q i ⟶ TZ q i) : Prop :=
  ∀ (U : Scheme.{0}) (ζ : Prim Q Γ(U, ⊤)) (ξ : Prim q Γ(U, ⊤)), ξ.1 = ζ.1 ^ (Q / q) → Sec.map π (genZ i ζ) = genZ i ξ
def DerDict : Prop := ∀ (R : Type) [CommRing R] (K : Cx R),
  letI := HasDerivedCategory.standard (Shv R)
  ∃ e : ∀ (F : Shv R) (n : ℤ), HK R K F n ≃+ (DerivedCategory.Q.obj K ⟶ ((DerivedCategory.singleFunctor (Shv R) 0).obj F)⟦n⟧),
    ∀ {F G : Shv R} (φ : F ⟶ G) (n : ℤ) (x : HK R K F n),
      e G n (HK.post R K φ n x) = e F n x ≫ ((DerivedCategory.singleFunctor (Shv R) 0).map φ)⟦n⟧'
def NatLES : Prop := ∀ (R : Type) [CommRing R] (K : Cx R),
  ∃ d : ∀ (S : ShortComplex (Shv R)), S.ShortExact → ∀ n : ℤ, HK R K S.X₃ n →+ HK R K S.X₁ (n + 1),
    (∀ (S : ShortComplex (Shv R)) (hS : S.ShortExact) (n : ℤ),
      Function.Exact (HK.post R K S.f n) (HK.post R K S.g n) ∧
      Function.Exact (HK.post R K S.g n) (d S hS n) ∧
      Function.Exact (d S hS n) (HK.post R K S.f (n + 1))) ∧
    ∀ (S T : ShortComplex (Shv R)) (hS : S.ShortExact) (hT : T.ShortExact) (φ : S ⟶ T) (n : ℤ) (x : HK R K S.X₃ n),
      HK.post R K φ.τ₁ (n + 1) (d S hS n x) = d T hT n (HK.post R K φ.τ₃ n x)
def ZHom : Prop := ∀ (F G : Shv ℤ) (f : ∀ U : Scheme.{0}, Sec F U →+ Sec G U),
  (∀ (V U : Scheme.{0}) (g : V ⟶ U) (a : Sec F U), Sec.res g (f U a) = f V (Sec.res g a)) →
  ∃ φ : F ⟶ G, ∀ (U : Scheme.{0}) (a : Sec F U), Sec.map φ a = f U a
def RedEx : Prop := ∀ (Q q : ℕ) [NeZero Q], q ∣ Q → ∀ i : ℤ, ∃ π : TZ Q i ⟶ TZ q i, IsRed Q q i π
def TwExt : Prop := ∀ (Q : ℕ) [NeZero Q] (i : ℤ) (M : Shv ℤ) (φ ψ : TZ Q i ⟶ M),
  (∀ (U : Scheme.{0}) (ζ : Prim Q Γ(U, ⊤)), Sec.map φ (genZ i ζ) = Sec.map ψ (genZ i ζ)) → φ = ψ
def RedEpi : Prop := ∀ (l : ℕ) [Fact l.Prime] (c a : ℕ), a ≤ c → ∀ (i : ℤ) (π : TZ (l ^ c) i ⟶ TZ (l ^ a) i),
  IsRed (l ^ c) (l ^ a) i π → Epi π
def RedKer : Prop := ∀ (Q e q : ℕ) [NeZero Q], Q = e * q → ∀ (i : ℤ) (π : TZ Q i ⟶ TZ q i), IsRed Q q i π →
  ∀ (U : Scheme.{0}) (y : Sec (TZ Q i) U), (Sec.map π y = 0 ↔ e • y = 0) ∧
    (Sec.map π y = 0 → Loc U fun V g => ∃ x : Sec (TZ Q i) V, q • x = Sec.res g y)
def TwSES : Prop := ∀ (l : ℕ) [Fact l.Prime] (b a : ℕ) (i : ℤ) (π₁ : TZ (l ^ (b + a)) i ⟶ TZ (l ^ a) i)
  (π₂ : TZ (l ^ (b + a)) i ⟶ TZ (l ^ b) i), IsRed _ _ i π₁ → IsRed _ _ i π₂ →
  ∃ ι : TZ (l ^ a) i ⟶ TZ (l ^ (b + a)) i, π₁ ≫ ι = l ^ b • 𝟙 _ ∧ ∃ w : ι ≫ π₂ = 0, (ShortComplex.mk ι π₂ w).ShortExact
def RestrRes : Prop := ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (F : Shv S),
  ∃ (T : Cx R) (σ : SemiMap (res S F) T) (ε : sgl ((restr φ).obj F) ⟶ T), QuasiIso ε ∧
    (∀ (U : Scheme.{0}) (s : ℤ), Function.Bijective (σ.app U s)) ∧
    ∀ (U : Scheme.{0}) (a : Sec F U), Sec.map (ε.f 0) (Sec.map (sglι ((restr φ).obj F)) (show Sec ((restr φ).obj F) U from a)) =
      σ.app U 0 (Sec.map (resι S F) a)
def SemiUniq : Prop := ∀ (S : Type) [CommRing S] (F : Shv S) (G : Shv ℤ) (ρ ρ' : SemiMap (res S F) (res ℤ G)),
  (∀ (U : Scheme.{0}) (a : Sec F U), ρ.app U 0 (Sec.map (resι S F) a) = ρ'.app U 0 (Sec.map (resι S F) a)) →
  ∀ (E : Spc) (n : ℤ) (x : H S E F n), ρ.op.app E n x = ρ'.op.app E n x
def RedPost : Prop := ∀ (Q q : ℕ) [NeZero Q], q ∣ Q → ∀ (i : ℤ) (π : TZ Q i ⟶ TZ q i), IsRed Q q i π →
  ∀ (E : Spc) (n : ℤ) (x : Ht Q E n i),
    restrH (Int.castRingHom (ZMod q)) E (tw q i) n (red Q q E n i x) =
      HK.post ℤ ((chains ℤ).obj E) π n (restrH (Int.castRingHom (ZMod Q)) E (tw Q i) n x)
end LateralTheory.KummerTheory.BockCut


