-- Prove2me | Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T07:50:25.730371+00:00
-- url     : https://prove2.me/theorems/1117b52f-2562-50de-96b8-cea2880268ef
-- title:
--   Prismatic Dieudonne Perfd
-- statement:
--   Definitions and structural lemmas for Prismatic Dieudonne Perfd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/PrismaticDieudonnePerfd.lean

import Mathlib
import Definitions.hex_8c.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_XiMulNu
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBaseChangePtsBijective
import Definitions.hex_a1.hex_09.Def_ReciprocityTheory_DualLattices_AinfFacts
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineThetaEqZeroIffFontaineXiElementDvd
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLogAExtends
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_25.hex_df.Thm_GlobalTheory_PrincipalCompletion_complete
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_69.hex_42.Thm_ReciprocityTheory_PGsh_Ainf_ker_theta
import Theorems.hex_01.hex_9a.Thm_ReciprocityTheory_PGsh_Ainf_theta_surj
import Theorems.hex_ef.hex_73.Thm_ReciprocityTheory_PGsh_Ainf_torsion_free
import Theorems.hex_89.hex_32.Thm_Reformulated_AutPerF_AcrisZero_ker_theta
import Theorems.hex_68.hex_d2.Thm_Reformulated_AutPerF_Ainf_ker_theta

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
namespace GlobalTheory.Published
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
structure CycPerfd (p : ℕ) [Fact p.Prime] : Type 1 where
  R : Type
  [ring : CommRing R]
  [nonunit : Fact ¬IsUnit (p : R)]
  [complete : IsAdicComplete (span {(p : R)}) R]
  reg : IsSMulRegular R (p : R)
  ε : PreTilt R p
  zeta_zero : zeta ε 0 = 1
  surj : Function.Surjective (fontaineTheta R p)
  ker_eq : RingHom.ker (fontaineTheta R p) = span {xi ε}
attribute [instance] CycPerfd.ring CycPerfd.nonunit CycPerfd.complete
def CycPerfd.Over {p : ℕ} [Fact p.Prime] (S S' : CycPerfd p) [Algebra S.R S'.R] (α : Ainf p S.R →+* Ainf p S'.R) : Prop :=
  (∀ a, fontaineTheta S'.R p (α a) = algebraMap S.R S'.R (fontaineTheta S.R p a)) ∧
    (∀ a, α (frobenius a) = frobenius (α a)) ∧ α (teichmuller p S.ε) = teichmuller p S'.ε
def CycPerfd.ofIntegers (p : ℕ) [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C]
    {v : Valuation C NNReal} (O : Type) [CommRing O] [Algebra O C]
    [Fact ¬IsUnit (p : O)] [IsAdicComplete (span {(p : O)}) O] (hv : v.Integers O) (ε : PreTilt O p)
    (hε : IsPrimitiveRoot (((_root_.frobeniusEquiv (PreTilt O p) p).symm ε).untilt) p) : CycPerfd p where
  R := O
  reg := fun a b h => sub_eq_zero.1 (ReciprocityTheory.PGsh.Ainf.torsion_free p O hv 1 _ (by
    have h' : (p : O) * a = (p : O) * b := h
    rw [pow_one, sub_mul, mul_comm a, mul_comm b, h', sub_self]))
  ε := ε
  zeta_zero := (zeta_succ_pow ε 0).symm.trans hε.pow_eq_one
  surj := ReciprocityTheory.PGsh.Ainf.theta_surj p O hv
  ker_eq := ReciprocityTheory.PGsh.Ainf.ker_theta p O hv ε hε
def PrismaticDieudonnePerfd : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
  ∃ (M : ∀ S : CycPerfd p, PDivGroup p S.R → ModuleCat.{0} (Ainf p S.R))
    (map : ∀ (S : CycPerfd p) (G H : PDivGroup p S.R), (G ⟶ H) →+ (M S H →ₗ[Ainf p S.R] M S G))
    (φ : ∀ (S : CycPerfd p) (G : PDivGroup p S.R), M S G →ₛₗ[(frobenius : Ainf p S.R →+* Ainf p S.R)] M S G)
    (lie : ∀ (S : CycPerfd p) (G : PDivGroup p S.R), M S G →ₛₗ[fontaineTheta S.R p] G.dual.Lie)
    (du : ∀ (S : CycPerfd p) (G : PDivGroup p S.R), M S G.dual ≃ₗ[Ainf p S.R] Module.Dual (Ainf p S.R) (M S G))
    (l : ∀ S : CycPerfd p, M S (PDivGroup.mu p S.R)) (e : ∀ S : CycPerfd p, M S (const p S.R)),
    (∀ (S : CycPerfd p) (G : PDivGroup p S.R), Module.Projective (Ainf p S.R) (M S G) ∧ Module.Finite (Ainf p S.R) (M S G) ∧
      (∀ q, Module.rankAtStalk (R := Ainf p S.R) (M S G) q = G.height) ∧
      (∀ m, ∃ n, φ S G n = frobenius (xi S.ε) • m) ∧
      Module.Projective S.R G.dual.Lie ∧ Module.Finite S.R G.dual.Lie ∧ Function.Surjective (lie S G) ∧
      (∀ m, lie S G m = 0 ↔ ∃ n, φ S G m = frobenius (xi S.ε) • n) ∧
      map S G G (𝟙 G) = LinearMap.id) ∧
    (∀ (S : CycPerfd p) (G H K : PDivGroup p S.R) (f : G ⟶ H) (g : H ⟶ K),
      map S G K (f ≫ g) = map S G H f ∘ₗ map S H K g) ∧
    (∀ (S : CycPerfd p) (G H : PDivGroup p S.R) (f : G ⟶ H) (m : M S H),
      map S G H f (φ S H m) = φ S G (map S G H f m) ∧
      lie S G (map S G H f m) = lieMap H.dual G.dual (dualHom G H f) (lie S H m) ∧
      ∀ x : M S G.dual, du S H (map S H.dual G.dual (dualHom G H f) x) m = du S G x (map S G H f m)) ∧
    (∀ S : CycPerfd p, Function.Bijective (LinearMap.toSpanSingleton (Ainf p S.R) _ (l S)) ∧
      Function.Bijective (LinearMap.toSpanSingleton (Ainf p S.R) _ (e S)) ∧
      φ S _ (l S) = frobenius (xi S.ε) • l S ∧ φ S _ (e S) = e S ∧
      map S _ _ (epsHom (zeta S.ε) S.zeta_zero (zeta_succ_pow S.ε)) (l S) = Sandwich.mu S.ε • e S ∧
      du S (PDivGroup.mu p S.R) (e S) (l S) = 1) ∧
    ∀ (S S' : CycPerfd p) [Algebra S.R S'.R] (α : Ainf p S.R →+* Ainf p S'.R), S.Over S' α →
      ∃ bc : ∀ G : PDivGroup p S.R, M S G →ₛₗ[α] M S' (G.baseChange S'.R),
        (∀ G, Submodule.span (Ainf p S'.R) (Set.range (bc G)) = ⊤ ∧ ∀ m, bc G (φ S G m) = φ S' _ (bc G m)) ∧
        (∀ (G H : PDivGroup p S.R) (f : G ⟶ H) (m : M S H),
          bc G (map S G H f m) = map S' _ _ (baseChangeMap S'.R f) (bc H m)) ∧
        ∀ j : PDivGroup.mu p S'.R ⟶ (PDivGroup.mu p S.R).baseChange S'.R,
          (∀ n, j.app n (1 ⊗ₜ AddMonoidAlgebra.single 1 1) = AddMonoidAlgebra.single 1 1) →
            map S' _ _ j (bc _ (l S)) = l S'
end GlobalTheory.Published


