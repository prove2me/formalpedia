-- Prove2me | Definitions.hex_19.hex_64.Def_ZilberPinkConjecture_PureShimura_ZilberPink
-- name    : ZilberPinkConjecture_PureShimura_ZilberPink
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:09:58.94512+00:00
-- url     : https://prove2.me/theorems/19645158-1b53-57bf-84ff-92c9c36753a9
-- title:
--   Zilber-Pink statement for pure Shimura data
-- statement:
--   A statement saying that for every Lie lattice, period point and arithmetic subgroup, the setup is well defined, each subvariety has finitely many optimal subvarieties, and atypical components are finitely controlled.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:103

import Mathlib
import Definitions.hex_07.hex_7d.Def_Common_PureShimura_Optimal
import Definitions.hex_00.hex_a8.Def_ZilberPinkConjecture_PureShimura_Arithmetic
import Definitions.hex_f6.hex_08.Def_ZilberPinkConjecture_PureShimura_AtypFinite
import Definitions.hex_c3.hex_a8.Def_ZilberPinkConjecture_PureShimura_WellDefined

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkConjecture
namespace PureShimura
open Matrix Complex
variable {n : ℕ} (L : Common.PureShimura.LieLattice n)
variable (J₀ : Fin n → ℝ)
variable (Γ : Subgroup (GL (Fin n) ℤ))

def ZilberPink : Prop :=
  ∀ (n : ℕ) (L : Common.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
    J₀ ∈ Common.PureShimura.periodPoints L → Arithmetic L J₀ Γ →
      WellDefined L J₀ Γ ∧ (∀ V, Common.PureShimura.Subvariety L J₀ Γ V → {W | Common.PureShimura.Optimal L J₀ Γ V W}.Finite) ∧ AtypFinite L J₀ Γ


