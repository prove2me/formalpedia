-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PK.Gen1.princ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:31:26.923311+00:00
-- url     : https://prove2.me/submissions/3aa830be-c24b-4dca-8136-ee5b66df227c

import Definitions.hex_c7.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_CintIdx
import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_c8.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_FixedPointCriteria_IntDown
import Theorems.hex_38.hex_19.Thm_UpperTheory_V_Z_Sym_Loc_PK_Gen1_int_iff
import Theorems.hex_9a.hex_00.Thm_UpperTheory_V_Z_Sym_Loc_isIntegral_of_trace_norm
import Theorems.hex_bd.hex_22.Thm_UpperTheory_V_Z_Sym_Loc_latCls


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PK
open QuadraticAlgebra Matrix UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ τ : K}
namespace UpperTheory.V.Z.Sym.Loc.PK
namespace Gen1
theorem _root_.solution (L : IsLoc O Δ) (hτ : τ ^ 2 - 4 ≠ 0) {x : Etau K τ} (h : Gen1 O x) {S : Set (Etau K τ)} (hS : IsLat O τ S) (hx : ∀ w ∈ S, x * w ∈ S) :
    ∃ u : (Etau K τ)ˣ, ∀ w, w ∈ S ↔ IsIntegral O (((u⁻¹ : (Etau K τ)ˣ) : Etau K τ) * w) := by
  haveI := L.frac
  obtain ⟨y, x', h0, ⟨t, ht⟩, ⟨n, hn⟩, rfl⟩ := latCls O K Δ τ L hτ S hS
  have hi : IsIntegral O x' := isIntegral_of_trace_norm t n ht.symm hn.symm
  obtain ⟨_, hw, e⟩ := hx _ ⟨1, Submodule.subset_span (by simp), rfl⟩
  obtain ⟨p, q, rfl⟩ := Submodule.mem_span_pair.1 hw
  have e' : p • (1 : Etau K τ) + q • x' = x := by
    refine (Units.mul_right_inj y).1 ?_
    simpa [mul_comm] using e
  refine ⟨y, fun w => ⟨?_, fun hw => ?_⟩⟩
  · rintro ⟨_, hw, rfl⟩
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hw
    rw [Units.inv_mul_cancel_left]
    exact (isIntegral_one.smul a).add (hi.smul b)
  · obtain ⟨a, b, e⟩ := (h.int_iff L _).1 hw
    refine ⟨_, Submodule.mem_span_pair.2 ⟨a + b * p, b * q, rfl⟩, ?_⟩
    have : (a + b * p) • (1 : Etau K τ) + (b * q) • x' = ((y⁻¹ : (Etau K τ)ˣ) : Etau K τ) * w := by
      rw [e, ← e']; simp only [Algebra.smul_def, map_add, map_mul]; ring
    change (y : Etau K τ) * _ = w
    rw [this, Units.mul_inv_cancel_left]
end Gen1
end UpperTheory.V.Z.Sym.Loc.PK
