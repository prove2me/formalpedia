-- Prove2me | Definitions.hex_67.hex_5d.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Divisibility__PrismaticFilteredAtOfIntegersAt_fd408b36d6932f8b
-- name    : P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Divisibility__PrismaticFilteredAtOfIntegersAt_fd408b36d6932f8b
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:31:12.938536+00:00
-- url     : https://prove2.me/theorems/675dc99a-b84a-5290-b83f-55372e1f23ec
-- title:
--   Prismatic Filtered At Of Integers At
-- statement:
--   Definitions and structural lemmas for Prismatic Filtered At Of Integers At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/PublishedTheorems/Divisibility₂/PrismaticFilteredAtOfIntegersAt.lean

import Mathlib
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1d.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SettingInhabited_bf38ba281c486211
import Definitions.hex_a9.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeAtOfPrismaticDieudonneAt
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_7b.hex_fe.Thm_GlobalTheory_LengthDualFunctional_main
import Theorems.hex_1f.hex_56.Thm_GlobalTheory_LengthQuotientSpanValuation_main
import Theorems.hex_b7.hex_88.Thm_GlobalTheory_PadicComplexHost_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main
import Theorems.hex_42.hex_27.Thm_ReciprocityTheory_PGsh_Ainf_zeta_succ_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector Ideal
namespace GlobalTheory.CompanionTheory.Published
open GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
def PrismaticDieudonneIntegersAt {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (span {(p : O)}) O] (ε : PreTilt O p) (h0 : zeta ε 0 = 1) : Prop :=
  ∃ (M : PDivGroup p O → ModuleCat.{0} (Ainf p O))
    (map : ∀ G H : PDivGroup p O, (G ⟶ H) →+ (M H →ₗ[Ainf p O] M G))
    (φ : ∀ G : PDivGroup p O, M G →ₛₗ[(frobenius : Ainf p O →+* Ainf p O)] M G)
    (lie : ∀ G : PDivGroup p O, M G →ₛₗ[fontaineTheta O p] G.dual.Lie)
    (du : ∀ G : PDivGroup p O, M G.dual ≃ₗ[Ainf p O] Module.Dual (Ainf p O) (M G))
    (l : M (PDivGroup.mu p O)) (e : M (const p O)),
    (∀ G : PDivGroup p O, Module.Projective (Ainf p O) (M G) ∧ Module.Finite (Ainf p O) (M G) ∧
      (∀ q, Module.rankAtStalk (R := Ainf p O) (M G) q = G.height) ∧
      (∀ m, ∃ n, φ G n = frobenius (xi ε) • m) ∧
      Function.Surjective (lie G) ∧ (∀ m, lie G m = 0 ↔ ∃ n, φ G m = frobenius (xi ε) • n) ∧
      map G G (𝟙 G) = LinearMap.id) ∧
    (∀ (G H K : PDivGroup p O) (f : G ⟶ H) (g : H ⟶ K), map G K (f ≫ g) = map G H f ∘ₗ map H K g) ∧
    (∀ (G H : PDivGroup p O) (f : G ⟶ H) (m : M H),
      map G H f (φ H m) = φ G (map G H f m) ∧
      lie G (map G H f m) = lieMap H.dual G.dual (dualHom G H f) (lie H m) ∧
      ∀ x : M G.dual, du H (map H.dual G.dual (dualHom G H f) x) m = du G x (map G H f m)) ∧
    Function.Bijective (LinearMap.toSpanSingleton (Ainf p O) _ l) ∧
    Function.Bijective (LinearMap.toSpanSingleton (Ainf p O) _ e) ∧
    φ _ l = frobenius (xi ε) • l ∧ φ _ e = e ∧
    map _ _ (epsHom (zeta ε) h0 (zeta_succ_pow ε)) l = Sandwich.mu ε • e ∧
    du (PDivGroup.mu p O) e l = 1
def PrismaticDieudonneIntegers : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C], v.Integers O →
    ∀ [Fact ¬IsUnit (p : O)] [IsAdicComplete (span {(p : O)}) O] (ε : PreTilt O p)
      (hε : IsPrimitiveRoot (root ε).untilt p),
      PrismaticDieudonneIntegersAt ε (GlobalTheory.Dieudonne.untilt_root_zero hε)
end GlobalTheory.CompanionTheory.Published
namespace GlobalTheory.CompanionTheory.Ar.Prism
open GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich
def PrismaticFilteredAt {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (span {(p : O)}) O] (ε : PreTilt O p) : Prop :=
  ∃ (M : PDivGroup p O → ModuleCat.{0} (Ainf p O))
    (map : ∀ G H : PDivGroup p O, (G ⟶ H) →+ (M H →ₗ[Ainf p O] M G))
    (φ : ∀ G : PDivGroup p O, M G →ₛₗ[(frobenius : Ainf p O →+* Ainf p O)] M G)
    (lie : ∀ G : PDivGroup p O, M G →ₛₗ[fontaineTheta O p] G.dual.Lie)
    (du : ∀ G : PDivGroup p O, M G.dual ≃ₗ[Ainf p O] Module.Dual (Ainf p O) (M G))
    (l : M (PDivGroup.mu p O)) (e : M (const p O)),
    (∀ G : PDivGroup p O, Module.Projective (Ainf p O) (M G) ∧ Module.Finite (Ainf p O) (M G) ∧
      (∀ q, Module.rankAtStalk (R := Ainf p O) (M G) q = G.height) ∧
      (∀ m, ∃ n, φ G n = frobenius (xi ε) • m) ∧
      Function.Surjective (lie G) ∧ (∀ m, lie G m = 0 ↔ ∃ n, φ G m = frobenius (xi ε) • n) ∧
      (∀ (x : M G.dual) (m : M G), du G (φ G.dual x) (φ G m) = frobenius (xi ε) * frobenius (du G x m)) ∧
      map G G (𝟙 G) = LinearMap.id) ∧
    (∀ (G H K : PDivGroup p O) (f : G ⟶ H) (g : H ⟶ K), map G K (f ≫ g) = map G H f ∘ₗ map H K g) ∧
    (∀ (G H : PDivGroup p O) (f : G ⟶ H) (m : M H),
      map G H f (φ H m) = φ G (map G H f m) ∧
      lie G (map G H f m) = lieMap H.dual G.dual (dualHom G H f) (lie H m) ∧
      ∀ x : M G.dual, du H (map H.dual G.dual (dualHom G H f) x) m = du G x (map G H f m)) ∧
    (Function.Bijective (LinearMap.toSpanSingleton (Ainf p O) _ l) ∧
      Function.Bijective (LinearMap.toSpanSingleton (Ainf p O) _ e) ∧
      φ _ l = frobenius (xi ε) • l ∧ φ _ e = e) ∧
    Function.Injective (map (const p O) (PDivGroup.mu p O)) ∧
    ∀ u : M (PDivGroup.mu p O) →ₗ[Ainf p O] M (const p O), (∀ m, u (φ _ m) = φ _ (u m)) →
      ∃ f, map (const p O) (PDivGroup.mu p O) f = u
def PrismaticFiltered : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C], v.Integers O →
    ∀ [Fact ¬IsUnit (p : O)] [IsAdicComplete (span {(p : O)}) O] (ε : PreTilt O p),
      IsPrimitiveRoot (root ε).untilt p → PrismaticFilteredAt ε
section Proofs
open GlobalTheory.PrismHodge GlobalTheory.Dieudonne GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
example (h : Published.PrismaticDieudonneIntegers) (p : ℕ) [Fact p.Prime] :
    ∃ (_ : Fact ¬IsUnit ((p : ℕ) : 𝓞_ℂ_[p]))
      (_ : IsAdicComplete (span {((p : ℕ) : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p]) (ε : PreTilt 𝓞_ℂ_[p] p)
      (hε : IsPrimitiveRoot (root ε).untilt p),
      Published.PrismaticDieudonneIntegersAt ε (untilt_root_zero hε) := by
  obtain ⟨h1, h2, ε, hv, hε⟩ := PadicComplexHost.main p
  exact ⟨h1, h2, ε, hε, h p ℂ_[p] Valued.v _ hv ε hε⟩
end Proofs
end GlobalTheory.CompanionTheory.Ar.Prism


