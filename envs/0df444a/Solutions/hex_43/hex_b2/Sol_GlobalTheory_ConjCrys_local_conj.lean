-- Prove2me | solution 1 for GlobalTheory.ConjCrys.local_conj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:23:24.446734+00:00
-- url     : https://prove2.me/submissions/063b4265-bd4f-4ee6-950d-a5fbe120c8f8

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_6e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsCrystallineJumpsOfIsIsoMatrixGaloisRepresentat
import Definitions.hex_03.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankDdREqOfEquiv
import Theorems.hex_a0.hex_88.Thm_GlobalTheory_ConjCrys_finrank_ddR_eq_of_equiv
import Theorems.hex_94.hex_2b.Thm_GlobalTheory_ConjCrys_linOf_repE
import Theorems.hex_1b.hex_c9.Thm_GlobalTheory_HTW_Rec_isCrys_of_equiv
import Theorems.hex_dd.hex_47.Thm_GlobalTheory_HTW_Rec_multV_eq_of_equiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.ExpFrame Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N ReciprocityTheory.Gal Formalism.ConjugateSelfDual Polynomial
open Formalism.WeaklyAdmissibleFiltrations Module
noncomputable section
open GlobalTheory GlobalTheory.ConjCrys
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] {Gw : Subgroup (Ω ≃ₐ[E] Ω)}
  (Bw : LocBridge l E Ω Gw O) {m : ℕ}
theorem solution (L : FinExt l) (M : GL (Fin m) ↥L.1) (r : ↥Gw →* GL (Fin m) ↥L.1) :
    (Bw.IsCrysE P L r → Bw.IsCrysE P L ((MulAut.conj M⁻¹).toMonoidHom.comp r)) ∧
    (Bw.IsdRE P L r → Bw.IsdRE P L ((MulAut.conj M⁻¹).toMonoidHom.comp r)) ∧
    ∀ τ a, Bw.multE P L ((MulAut.conj M⁻¹).toMonoidHom.comp r) τ a = Bw.multE P L r τ a := by
  have he := linOf_repE Bw L M r
  refine ⟨fun h => GlobalTheory.HTW.Rec.isCrys_of_equiv _ (linOf M) he h, fun h => ?_, fun τ a =>
    GlobalTheory.HTW.Rec.multV_eq_of_equiv _ (linOf M) he τ a⟩
  unfold LocBridge.IsdRE at h ⊢
  rw [finrank_ddR_eq_of_equiv _ (linOf M) he, h]
