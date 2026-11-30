-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.KP.LL.biHom_plus
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T08:33:30.730584+00:00
-- url     : https://prove2.me/submissions/b93c6475-d0cc-412e-aef2-35a82bc9c8cc

import Definitions.hex_20.hex_db.Def_Formalism_ThetaLogCoordinates_BihomogeneousPairs_LetterChainEmbeddings_ChainEmbInj
import Definitions.hex_f7.hex_66.Def_Formalism_ThetaLogCoordinates_BihomogeneousPairs_LetterChainEmbeddings_BiHomPlus
import Theorems.hex_a4.hex_0c.Thm_Formalism_InvariantFactorPaths_KP_LL_wU_ne_xi
import Theorems.hex_f5.hex_cc.Thm_Formalism_InvariantFactorPaths_KP_LL_yz_pol
import Theorems.hex_2d.hex_eb.Thm_Formalism_InvariantFactorPaths_KP_LL_biHom_span
import Theorems.hex_e3.hex_9e.Thm_Formalism_InvariantFactorPaths_KP_LL_chainEmb_inj
import Theorems.hex_af.hex_db.Thm_Formalism_InvariantFactorPaths_KP_LL_supp_gen
import Theorems.hex_b4.hex_cc.Thm_Formalism_InvariantFactorPaths_KP_LL_xi_notin
import Theorems.hex_cc.hex_84.Thm_Formalism_InvariantFactorPaths_KP_LL_xi_supp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.KP Formalism.InvariantFactorPaths.KP.LL
open Formalism.GM
open MvPolynomial Finset Formalism.GM.M
variable {p : ℕ} [Fact p.Prime] {N r : ℕ} [NeZero r] {D : BlockData N}
namespace Formalism.InvariantFactorPaths.KP.LL
theorem _root_.solution (j : Fin D.T.t → ℕ) (jp : ℕ) :
    ∀ x ∈ Lat p D (r := r) j jp, BiHom (wU D) (xiVar N r D.T.t) ((D.lettersAt j jp).deg D.uPos) (D.B - jp) x := by
  intro x hx
  refine biHom_span (S := {x | ∃ y ∈ YZ p (r := r) (D.lettersAt j jp) D.T.J D.T.thr,
    ∃ g ∈ XiPolZ p N r D.T.t (D.B - jp), x = rename (chainEmb N r D.T.t) y * g}) ?_ x hx
  rintro _ ⟨y, hy, g, hg, rfl⟩ m hm
  obtain ⟨m1, hm1, m2, hm2, rfl⟩ := supp_gen (p := p) (D := D) (hm := hm)
  have hdeg : MultiDeg (D.lettersAt j jp) m1 :=
    ((MvPolynomial.mem_restrictSupport_iff ℚ_[p]).1 (yz_pol hy)) hm1
  have hxi := (xi_supp (p := p) (D := D) (hg := hg) (hm2 := hm2))
  constructor
  · simp only [Finsupp.add_apply]
    rw [Finset.sum_add_distrib]
    have e1 : ∀ c, Finsupp.mapDomain (chainEmb N r D.T.t) m1 (wU D c) = m1 (D.uPos, c) := fun c => by
      show Finsupp.mapDomain (chainEmb N r D.T.t) m1 (chainEmb N r D.T.t (D.uPos, c)) = _
      rw [Finsupp.mapDomain_apply (chainEmb_inj (D := D))]
    have e2 : ∀ c, m2 (wU D c) = 0 := fun c => hxi.1 _ (fun d => wU_ne_xi c d)
    simp only [e1, e2, Finset.sum_const_zero, add_zero]
    exact hdeg _
  · simp only [Finsupp.add_apply]
    rw [Finset.sum_add_distrib]
    have e1 : ∀ c, Finsupp.mapDomain (chainEmb N r D.T.t) m1 (xiVar N r D.T.t c) = 0 := fun c =>
      Finsupp.mapDomain_notin_range _ _ (xi_notin (D := D) c)
    simp only [e1, Finset.sum_const_zero, zero_add]
    exact hxi.2
end Formalism.InvariantFactorPaths.KP.LL
