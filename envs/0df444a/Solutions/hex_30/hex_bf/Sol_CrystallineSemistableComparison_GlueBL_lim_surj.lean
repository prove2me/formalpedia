-- Prove2me | solution 1 for CrystallineSemistableComparison.GlueBL.lim_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:43:30.696934+00:00
-- url     : https://prove2.me/submissions/0155f0d7-8faf-4f3b-b942-063eb604d9c5

import Mathlib
import Definitions.hex_02.hex_71.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimAlg
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_06.hex_6d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_LimSurjFil
import Theorems.hex_b0.hex_87.Thm_CrystallineSemistableComparison_P_lim_upTo
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison
open CrystallineSemistableComparison.GlueBL
variable {R : Type} [CommRing R]
variable {Γ Γ' : Type} {S S' : ℕ → Sys.{1} R} {σ : Γ → R →+* R} {σ' : Γ' → R →+* R}
  {act : ∀ j g, Sys.Hom (S j) (S j) (σ g)} {act' : ∀ j g, Sys.Hom (S' j) (S' j) (σ' g)}
  {one : ∀ n, (S 0).M n} {one' : ∀ n, (S' 0).M n}
  {cup : ∀ n i j, (S i).M n → (S j).M n → (S (i + j)).M n} {cup' : ∀ n i j, (S' i).M n → (S' j).M n → (S' (i + j)).M n}
variable {A B : Sys.{1} R}
namespace CrystallineSemistableComparison.GlueBL
theorem _root_.solution (φ : Sys.Hom A B (RingHom.id R)) (a u t : R) (N : ℕ) (ht : t = a * u) (h : ∀ n, UpTo (a ^ N) (φ.f n))
    (y : B.lim) : ∃ x, φ.lim x = t ^ (2 * N) • y :=
  Exists.elim ((P.lim_upTo φ (a ^ N) h).2 y) fun x hx =>
    ⟨u ^ (2 * N) • x, by rw [map_smul, hx, smul_smul, ht, mul_pow, mul_comm (a ^ (2 * N)), pow_mul' a]⟩
end CrystallineSemistableComparison.GlueBL
