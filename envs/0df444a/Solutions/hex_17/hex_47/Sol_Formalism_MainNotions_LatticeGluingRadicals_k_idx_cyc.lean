-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.k_idx_cyc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:07:30.071841+00:00
-- url     : https://prove2.me/submissions/9f5486ba-78db-4394-8d56-77ce69f6746d

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
variable {E : Type} [Field E] [NumberField E]
variable {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {v : W} (hv : v ≠ 0) (d : 𝓞 E) :
    g_idx (Submodule.span (𝓞 E) {v}) (Submodule.span (𝓞 E) {d • v}) = Ideal.absNorm (Ideal.span {d}) := by
  have hinj : ∀ o : 𝓞 E, o • v = 0 → o = 0 := by
    intro o ho
    rw [← IsScalarTower.algebraMap_smul E o v] at ho
    rcases smul_eq_zero.1 ho with h | h
    · exact (map_eq_zero_iff (algebraMap (𝓞 E) E) (IsFractionRing.injective (𝓞 E) E)).1 h
    · exact absurd h hv
  let φ : 𝓞 E →ₗ[𝓞 E] (Submodule.span (𝓞 E) {v}) :=
    LinearMap.codRestrict _ (LinearMap.toSpanSingleton (𝓞 E) W v)
      (fun o => Submodule.smul_mem _ o (Submodule.mem_span_singleton_self v))
  have hφs : Function.Surjective φ := by
    rintro ⟨x, hx⟩
    obtain ⟨o, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨o, rfl⟩
  have hφi : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro o ho
    exact hinj o (congrArg Subtype.val ho)
  let e : 𝓞 E ≃ₗ[𝓞 E] (Submodule.span (𝓞 E) {v}) := LinearEquiv.ofBijective φ ⟨hφi, hφs⟩
  have hmap : Submodule.map (e : 𝓞 E →ₗ[𝓞 E] (Submodule.span (𝓞 E) {v})) (Ideal.span {d}) =
      (Submodule.span (𝓞 E) {d • v}).comap (Submodule.span (𝓞 E) {v}).subtype := by
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨o, ho, h⟩
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 ho
      have : x = (t * d) • v := (congrArg Subtype.val h).symm
      show x ∈ Submodule.span (𝓞 E) {d • v}
      rw [this, mul_smul]
      exact Submodule.smul_mem _ t (Submodule.mem_span_singleton_self _)
    · intro h
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (show x ∈ Submodule.span (𝓞 E) {d • v} from h)
      refine ⟨t * d, Ideal.mem_span_singleton'.2 ⟨t, rfl⟩, ?_⟩
      apply Subtype.ext
      show (t * d) • v = x
      rw [mul_smul, ht]
  unfold g_idx
  rw [← hmap]
  have q := Submodule.Quotient.equiv (Ideal.span {d} : Submodule (𝓞 E) (𝓞 E)) _ e rfl
  rw [← Nat.card_congr q.toEquiv]
  rfl
end Formalism.MainNotions.LatticeGluingRadicals
