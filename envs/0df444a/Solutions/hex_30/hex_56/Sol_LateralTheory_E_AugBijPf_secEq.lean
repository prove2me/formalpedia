-- Prove2me | solution 1 for LateralTheory.E.AugBijPf.secEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:07:33.723798+00:00
-- url     : https://prove2.me/submissions/7c0ed8d8-bf9d-495d-af31-dddac024e887

import Definitions.hex_af.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_AugBij
import Definitions.hex_db.hex_79.Def_Development_EtaleCohomology_EtaleSheaves_AugBijPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.AugBijPf
namespace LateralTheory.E.AugBijPf
theorem _root_.solution (hE : GenEq) {q : ℕ} {U : Scheme.{0}} (ζ : Prim q Γ(U, ⊤)) (a : (twF q 0).obj Γ(U, ⊤)) :
    ∃ m : ℤ, ofRings.sec (twF q 0) U a = m • twGen 0 ζ := by
  induction a using Submodule.Quotient.induction_on with
  | H a =>
  induction a using Finsupp.induction_linear with
  | zero => exact ⟨0, by rw [zero_smul]; exact map_zero ((toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ twF q 0)).app _).hom⟩
  | add a b ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    refine ⟨m + n, ?_⟩
    rw [add_smul, ← hm, ← hn, Submodule.Quotient.mk_add]
    exact map_add ((toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ twF q 0)).app _).hom _ _
  | single ξ c =>
    refine ⟨(c.down.cast : ℤ), ?_⟩
    have h1 : Finsupp.single ξ c = c • Finsupp.single ξ (1 : ULift.{1} (ZMod q)) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, Submodule.Quotient.mk_smul]
    have h2 : ofRings.sec (twF q 0) U (c • Submodule.Quotient.mk (Finsupp.single ξ 1)) =
        c • twGen 0 ξ := map_smul ((toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ twF q 0)).app _).hom _ _
    refine h2.trans ?_
    rw [hE q U ξ ζ, ← Int.cast_smul_eq_zsmul (ULift.{1} (ZMod q))]
    congr 1
    apply ULift.ext
    rw [ULift.down_intCast, ZMod.intCast_cast, ZMod.cast_id', id_eq]
end LateralTheory.E.AugBijPf
