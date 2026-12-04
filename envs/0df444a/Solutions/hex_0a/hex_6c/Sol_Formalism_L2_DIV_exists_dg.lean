-- Prove2me | solution 1 for Formalism.L2.DIV.exists_dg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:20:36.492575+00:00
-- url     : https://prove2.me/submissions/b5d9267e-cff7-4c8b-9310-db65fab6e54f

import Mathlib
import Definitions.hex_e5.hex_52.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundStatement
import Definitions.hex_ba.hex_29.Def_Formalism_LocalToGlobal_Divisibility_LinkDef

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (A : FamIn K G Pl0 T m) {s : ℕ} (hOk : A.fam.Ok s) (P0 : Subgroup G) (ψ0 : P0 →* Kˣ) :
    ∃ dg : ℕ, 0 < dg ∧ ∀ j t, (A.fam.L j t).DG (A.fam.lvlA P0 ψ0) ∣ dg := by
  have : Finite T := hOk.tup_fin
  have := Fintype.ofFinite T
  have hpos : ∀ j t, 0 < (A.fam.L j t).DG (A.fam.lvlA P0 ψ0) := by
    intro j t
    unfold BlockDat.DG
    refine Nat.mul_pos Nat.card_pos (Nat.pos_of_ne_zero ?_)
    unfold CSD.DGam
    rw [Ne, Finset.lcm_eq_zero_iff]
    rintro ⟨c, -, hc⟩
    exact (Fintype.card_pos (α := ((A.fam.L j t).S.Gam c))).ne' hc
  exact ⟨∏ p : Fin m × T, (A.fam.L p.1 p.2).DG (A.fam.lvlA P0 ψ0), Finset.prod_pos fun p _ => hpos p.1 p.2,
    fun j t => Finset.dvd_prod_of_mem (fun p : Fin m × T => (A.fam.L p.1 p.2).DG (A.fam.lvlA P0 ψ0))
      (Finset.mem_univ (j, t))⟩
end Formalism.L2.DIV
