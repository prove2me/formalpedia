-- Prove2me | solution 1 for KrohnRhodes.main_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T04:07:02.613452+00:00
-- url     : https://prove2.me/submissions/fdfb9a92-6ed7-4b43-bd7c-679253cddf47

module
public import Definitions.hex_84.hex_46.Def_KrohnRhodes_Defs
public import Mathlib
public import Definitions.hex_e8.hex_9f.Def_KrohnRhodes_Foundations_WreathProduct
public import Definitions.hex_44.hex_2e.Def_KrohnRhodes_Foundations_LocalDivisor
public import Definitions.hex_f6.hex_51.Def_KrohnRhodes_Foundations_ConstantMaps
public import Definitions.hex_0a.hex_c8.Def_KrohnRhodes_Foundations_Division
public import Definitions.hex_dd.hex_f2.Def_KrohnRhodes_Foundations_MonoidWreathBridge
public import Definitions.hex_1e.hex_6b.Def_KrohnRhodes_Foundations_KrasnerKaloujnine
public import Definitions.hex_33.hex_ca.Def_KrohnRhodes_FactorTower
public import Definitions.hex_d6.hex_e7.Def_KrohnRhodes_PrimeDecomposition
public import Theorems.hex_0c.hex_18.Thm_KrohnRhodes_closure_monoid_gen
public import Theorems.hex_f0.hex_36.Thm_KrohnRhodes_sgdiv_of_covering
public import Theorems.hex_e1.hex_34.Thm_KrohnRhodes_dks_proj_surjective
public import Theorems.hex_57.hex_be.Thm_KrohnRhodes_cover_const_end
public import Theorems.hex_c0.hex_a7.Thm_KrohnRhodes_cover_act_of_mem
public import Theorems.hex_42.hex_e2.Thm_KrohnRhodes_cover_act_c

set_option autoImplicit true
@[expose] public section
public section
set_option linter.unusedFintypeInType false
open KrohnRhodes
open Green
namespace KrohnRhodes
theorem _root_.solution {M Q : Type} [Monoid M] [DecidableEq M] [Nonempty Q]
    (act : M →* Function.End Q) (A : Finset M)
    (_hA : Submonoid.closure (A : Set M) = ⊤) (c : M) (N : Submonoid M)
    (_hN : ((A.erase c : Finset M) : Set M) ⊆ (N : Set M)) :
    SgDiv ↥(closureMonoid act)
      (WreathProduct ↥(closureMonoid (localActHom act c))
        ↥(closureMonoid (extAct act N)) (Q ⊕ ↥N)) := by
  -- Division from covering, at the decoding `dksProj` (surjective since `Q` is nonempty)
  -- and the generating set `act '' A ∪ {constants}` of the closure (`closure_monoid_gen`
  -- at the generation hypothesis `_hA`):
  refine sgdiv_of_covering (dks_proj_surjective act c N)
    ((⇑act) '' (A : Set M) ∪ Set.range (constEnd : Q → Function.End Q))
    (closureMonoid act) (closure_monoid_gen act (A : Set M) _hA) ?_
  rintro t (⟨a, ha, rfl⟩ | ⟨x, rfl⟩)
  · -- Generators `act a`, `a ∈ A`: family 3 covers the chosen `c`, family 2 covers the
    -- members of `N` — and `a ≠ c` lands in `N` through the containment `_hN`.
    by_cases hac : a = c
    · rw [hac]
      exact cover_act_c act c N
    · exact cover_act_of_mem act c N
        ⟨a, _hN (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hac, Finset.mem_coe.mp ha⟩))⟩
  · -- Constant generators: family 1.
    exact cover_const_end act c N x
end KrohnRhodes
