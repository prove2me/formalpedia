-- Prove2me | solution 1 for GlobalTheory.TriangularFrames.IsTriangular.mem_sub_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:36:17.610897+00:00
-- url     : https://prove2.me/submissions/9a1ebab8-aaa2-4958-a5cc-c32d1c5dc0cd

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_fa.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCohSubDegEqSum
import Theorems.hex_7c.hex_2b.Thm_GlobalTheory_QCoh_res_self
import Theorems.hex_68.hex_9a.Thm_GlobalTheory_TriangularFrames_IsTriangular_spn_le
import Theorems.hex_e0.hex_1c.Thm_GlobalTheory_TriangularFrames_res_mem_spn
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self val_res le_iSup_inf unitMod homOfLinear isoOfLinear toMod)
namespace GlobalTheory
namespace Twist
variable {X Y : Scheme.{0}}
variable {F G : X.Modules}
end Twist
end GlobalTheory
end
end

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.VB
open GlobalTheory.LB (resG_resG resG_self homOfLinear toMod fun_ext_of_cover)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory GlobalTheory.TriangularFrames
variable {C : Scheme.{0}} {F : C.Modules} {J : Type} {T : J → C.Opens} {κ : J → Type}
  [∀ j, Fintype (κ j)] {v : ∀ j, κ j → Γ(F, T j)} {α : Type}
variable [Fintype α] {rk : α → ℕ} {e : ∀ j, α ↪ κ j}
variable {g : α → ∀ j j', Γ(C, T j ⊓ T j')}
theorem solution (H : IsTriangular v rk e g) (hv : ∀ j, IsFrame (v j))
    {S : Finset α} (hS : ∀ a ∈ S, ∀ b, rk b < rk a → b ∈ S) (j : J) {V : C.Opens}
    (h : V ≤ T j) {x : Γ(F, V)} : x ∈ (sub hv e S).sec V ↔ x ∈ spn v e S j h := by
  constructor
  · intro hx
    have := hx j V le_rfl h
    rwa [resM_self] at this
  · intro hx j' W h₁ h₂
    exact H.spn_le hS j' j h₂ (h₁.trans h) (res_mem_spn hv h h₁ hx)
