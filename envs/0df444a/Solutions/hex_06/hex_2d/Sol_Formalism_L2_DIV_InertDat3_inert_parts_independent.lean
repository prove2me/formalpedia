-- Prove2me | solution 1 for Formalism.L2.DIV.InertDat3.inert_parts_independent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:39:18.920356+00:00
-- url     : https://prove2.me/submissions/1f00eb04-16b7-4afb-aa60-f8e619f8152f

import Mathlib
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
import Theorems.hex_3e.hex_de.Thm_Formalism_L2_DIV_InertDat3_inert_part_eq_comap
import Theorems.hex_9c.hex_6f.Thm_Formalism_L2_DIV_InertDat3_excl3
import Theorems.hex_32.hex_89.Thm_Formalism_L2_DIV_BlockDat_toF_injective
import Theorems.hex_68.hex_01.Thm_Formalism_L2_DIV_iSupIndep_comap
import Theorems.hex_c9.hex_f1.Thm_Formalism_L2_DIV_iSupIndep_eigSum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.InertDat3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty : Type}
  {B : BlockDat K G Pl0} (D : InertDat3 B I0 Ty) (ℓ : Lvl K G) (Z : Submodule K B.S.Forms)
namespace Formalism.L2.DIV.InertDat3
theorem _root_.solution (hc : Col.PairComm D.opAll) {ι : Type} (ps : ι → Typ3 K Pl0 I0 Ty)
    (hsep : ∀ i j, i ≠ j → D.DiffAt (ps i) (ps j)) : iSupIndep fun i => D.part3 ℓ Z (ps i) := by
  haveI : FiniteDimensional K B.S.Forms := Module.Finite.of_basis B.S.basis
  have hA : iSupIndep fun i => D.inertTypeEigenspaceSum (ps i) :=
    iSupIndep_eigSum (op := D.opAll) hc (fun i => D.HasRes3 (ps i))
      (fun i j hij x hx => D.excl3 (hsep i j hij) x hx)
  have e : (fun i => D.part3 ℓ Z (ps i)) = fun i => (D.inertTypeEigenspaceSum (ps i)).comap (B.toF ℓ Z) :=
    funext fun i => D.inert_part_eq_comap ℓ Z (ps i)
  rw [e]
  exact iSupIndep_comap (B.toF ℓ Z) (BlockDat.toF_injective (B := B) (ℓ := ℓ) (Z := Z)) hA
end Formalism.L2.DIV.InertDat3
