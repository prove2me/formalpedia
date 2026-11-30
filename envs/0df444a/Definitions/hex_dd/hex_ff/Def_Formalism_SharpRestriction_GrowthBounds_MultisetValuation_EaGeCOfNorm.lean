-- Prove2me | Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T20:52:57.504129+00:00
-- url     : https://prove2.me/theorems/ddff0ef9-ea12-5d07-9d6a-780583a760b3
-- title:
--   Ea Ge COf Norm
-- statement:
--   Definitions and structural lemmas for Ea Ge COf Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaGeCOfNorm.lean

import Definitions.hex_16.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaRestSExpVOf
import Definitions.hex_51.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaNuTwoLeOne
import Definitions.hex_02.hex_68.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_EGaussK
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_90.hex_ce.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_colH_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
def ea_ball (K' : Type) [NormedField K'] [IsUltrametricDist K'] : Subring K' where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    show ‖a * b‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by
    show ‖(1 : K')‖ ≤ 1
    rw [norm_one]
  add_mem' {a b} ha hb := le_trans (IsUltrametricDist.norm_add_le_max a b) (max_le ha hb)
  zero_mem' := by
    show ‖(0 : K')‖ ≤ 1
    rw [norm_zero]
    exact zero_le_one
  neg_mem' {a} ha := by
    show ‖-a‖ ≤ 1
    rw [norm_neg]
    exact ha
variable {p : ℕ} [hp : Fact p.Prime] {X : Sys p}
structure ea_NormExt (Y : Pend X) where
  K' : Type
  [nf : NormedField K']
  [um : IsUltrametricDist K']
  [a0 : Algebra (K0 p) K']
  [ac : Algebra Y.Kc K']
  [tw : IsScalarTower (K0 p) Y.Kc K']
  vp : K'
  vp_pow : vp ^ (p ^ 2 - 1) = (p : K')
  norm_p : ‖(p : K')‖ = (p : ℝ)⁻¹
  ball : ∀ x : Y.Kc, ‖algebraMap Y.Kc K' x‖ ≤ 1 ↔ x ∈ Y.Oc
attribute [instance] ea_NormExt.nf ea_NormExt.um ea_NormExt.a0 ea_NormExt.ac ea_NormExt.tw
def ea_RestNorm (Y : Pend X) : Prop := Nonempty (ea_NormExt Y)
instance ea_neZero (X : Sys p) (v : X.Pl) : NeZero (X.G.P.n' v / 2) :=
  ⟨by have := (X.std v).two_le; omega⟩
theorem ea_hn (X : Sys p) (v : X.Pl) : X.G.P.n' v = 2 * (X.G.P.n' v / 2) := by
  obtain ⟨k, hk⟩ := (X.std v).even
  omega
def ea_eS {n' ν : ℕ} [NeZero ν] (hn : n' = 2 * ν) : Fin n' ≃ ZMod (2 * ν) where
  toFun s := (s.val : ZMod (2 * ν))
  invFun x := ⟨x.val, by rw [hn]; exact ZMod.val_lt x⟩
  left_inv s := by
    apply Fin.ext
    show ((s.val : ZMod (2 * ν))).val = s.val
    exact ZMod.val_natCast_of_lt (by have := s.isLt; omega)
  right_inv x := by
    show ((x.val : ℕ) : ZMod (2 * ν)) = x
    exact ZMod.natCast_zmod_val x
abbrev ea_S (X : Sys p) (v : X.Pl) : Type := ZMod (2 * (X.G.P.n' v / 2))
def ea_e (X : Sys p) (v : X.Pl) : Fin (X.G.P.n' v) ≃ ea_S X v := ea_eS (ea_hn X v)
def ea_colN (X : Sys p) (v : X.Pl) (j : ℕ) (s : ea_S X v) : ℕ := (X.nuv v (j + 1) ((ea_e X v).symm s) 1).toNat
def ea_hts (X : Sys p) (v : X.Pl) (j : ℕ) (s : ea_S X v) (c : Fin (ea_colN X v j s)) : ℕ :=
  X.colHt v (j + 1) ((ea_e X v).symm s) c.val
theorem ea_hp (X : Sys p) (v : X.Pl) (j : ℕ) (s : ea_S X v) (c : Fin (ea_colN X v j s)) :
    ea_hts X v j s c ≤ NN X.G.P.m X.t j := ea_colH_le j _ _
def ea_Ic (X : Sys p) (v : X.Pl) (j : ℕ) (I : X.ColCh j) (s : ea_S X v) (c : Fin (ea_colN X v j s)) :
    Fin (ea_hts X v j s c) → Fin (NN X.G.P.m X.t (j + 1)) := fun i' => I v ((ea_e X v).symm s) c.val i'.val
def ea_TT (X : Sys p) (v : X.Pl) : Finset (ea_S X v) := (X.TT v).map (ea_e X v).toEmbedding
def ea_eps (X : Sys p) (v : X.Pl) (j : ℕ) :
    Formalism.InvariantFactorPaths.G7.ZV (X.G.P.n' v / 2) (NN X.G.P.m X.t j) (NN X.G.P.m X.t (j + 1)) → X.ZA j :=
  fun y => ⟨v, ((ea_e X v).symm y.1, y.2.1, y.2.2)⟩
def ea_Exp (X : Sys p) (v : X.Pl) (j i : ℕ) (I : X.ColCh j) : ℕ :=
  ∑ s : ea_S X v, ∑ c : Fin (ea_colN X v j s),
    (if s.val % 2 = 0 then
      min (ea_hts X v j s c) i -
        ((univ.image (ea_Ic X v j I s c)) ∩ univ.filter (fun b : Fin (NN X.G.P.m X.t (j + 1)) => b.val < i)).card
    else ((univ.image (ea_Ic X v j I s c)) ∩ univ.filter (fun b : Fin (NN X.G.P.m X.t (j + 1)) => b.val < i)).card)
def ea_BrJet (X : Sys p) : Prop :=
  ∀ (v : X.Pl) (j : ℕ) (K' : Type) [Field K'] (F : MvPowerSeries (X.ZA j) K') (I : X.ColCh j) (n : X.FrI j →₀ ℕ),
    MvPolynomial.coeff n (applyD (X.PIv j I v) F) = 0 ∨
      ∃ n', MvPolynomial.coeff n (applyD (X.PIv j I v) F) =
        MvPolynomial.coeff n' (Formalism.DworkPowerSeriesWeights.frameJet (ea_colN X v j) (ea_hts X v j) (ea_hp X v j) (ea_Ic X v j I)
          (resV (ea_eps X v j) F))
def ea_BrScale (X : Sys p) : Prop :=
  ∀ (v : X.Pl) (j i : ℕ) (K' : Type) [Field K'] (F : MvPowerSeries (X.ZA j) K') (I : X.ColCh j) (n : X.FrI j →₀ ℕ),
    MvPolynomial.coeff n (applyD (PIvS X j I (fun _ => i) v) F) = 0 ∨
      MvPolynomial.coeff n (applyD (PIvS X j I (fun _ => i) v) F) =
        (p : K') ^ (ea_Exp X v j i I) * MvPolynomial.coeff n (applyD (X.PIv j I v) F)
def ea_BrClass (X : Sys p) : Prop :=
  ∀ (v : X.Pl) (j : ℕ) (K' : Type) [NormedField K'] [IsUltrametricDist K'] (vp : K') (u : Fin (X.G.P.n' v) → K')
    (F : MvPowerSeries (X.ZA j) K'), ea_InClassA X (ea_ball K') j (X.hhA K' j v u) (atPi vp F) →
    Formalism.InvariantFactorPaths.G7.InClass (p : K') (Formalism.InvariantFactorPaths.G7.hhS p fun s => u ((ea_e X v).symm s))
      (MvPowerSeries.subst (fun x => MvPowerSeries.C vp * (MvPowerSeries.X x :
        MvPowerSeries (Formalism.InvariantFactorPaths.G7.ZV (X.G.P.n' v / 2) (NN X.G.P.m X.t j) (NN X.G.P.m X.t (j + 1))) K'))
        (resV (ea_eps X v j) F))
def ea_BrNum (X : Sys p) : Prop :=
  ∀ (v : X.Pl), ∀ j < X.mm,
    Formalism.GrowthSums.excessGain (p : ℝ) (ea_TT X v) (Formalism.InvariantFactorPaths.G7.dSet (ea_TT X v))
              (fun s => (Formalism.InvariantFactorPaths.G7.alG (ea_TT X v) (ea_colN X v j) (ea_hts X v j) s : ℝ))
              (fun s => (Formalism.InvariantFactorPaths.G7.capG (ea_TT X v) (ea_colN X v j) (ea_hts X v j) s : ℝ))
              (Formalism.InvariantFactorPaths.G7.deLoss p (NN X.G.P.m X.t j) (NN X.G.P.m X.t (j + 1)) (ea_TT X v)
                (Formalism.InvariantFactorPaths.G7.alG (ea_TT X v) (ea_colN X v j) (ea_hts X v j))
                (Formalism.InvariantFactorPaths.G7.lsG (ea_TT X v) (ea_colN X v j) (ea_hts X v j))) = X.g0v v (j + 1) ∧
    Formalism.GrowthSums.gainG (p : ℝ) (ea_TT X v) (Formalism.InvariantFactorPaths.G7.oddT (ea_TT X v))
              (fun s => (Formalism.InvariantFactorPaths.G7.alG (ea_TT X v) (ea_colN X v j) (ea_hts X v j) s : ℝ))
              (fun s => (Formalism.InvariantFactorPaths.G7.capG (ea_TT X v) (ea_colN X v j) (ea_hts X v j) s : ℝ))
              (Formalism.InvariantFactorPaths.G7.deLoss p (NN X.G.P.m X.t j) (NN X.G.P.m X.t (j + 1)) (ea_TT X v)
                (Formalism.InvariantFactorPaths.G7.alG (ea_TT X v) (ea_colN X v j) (ea_hts X v j))
                (Formalism.InvariantFactorPaths.G7.lsG (ea_TT X v) (ea_colN X v j) (ea_hts X v j))) = X.gv v (j + 1) ∧
    ∑ s ∈ ea_TT X v \ Formalism.InvariantFactorPaths.G7.oddT (ea_TT X v),
      (Formalism.InvariantFactorPaths.G7.alG (ea_TT X v) (ea_colN X v j) (ea_hts X v j) s : ℝ) = X.alEven v
end Formalism.MainNotions.FormalGroupSystem.Pf


