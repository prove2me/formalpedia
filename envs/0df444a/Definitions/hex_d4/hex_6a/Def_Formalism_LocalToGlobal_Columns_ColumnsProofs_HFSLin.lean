-- Prove2me | Definitions.hex_d4.hex_6a.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSLin
-- name    : Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSLin
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T08:10:49.442813+00:00
-- url     : https://prove2.me/theorems/d46a1e30-38f3-50a3-8cdb-81033cb2e53d
-- title:
--   HFSLin
-- statement:
--   Definitions and structural lemmas for HFSLin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSLin.lean

import Mathlib
import Definitions.hex_72.hex_ce.Def_Formalism_LocalToGlobal_Columns_HeckeInert
import Definitions.hex_66.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HfsAevalRestrict
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply


set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV
section HfsSplit
open Polynomial Module.End
variable {L W : Type} [Field L] [AddCommGroup W] [Module L W]
end HfsSplit
section Frame
variable {K L : Type} [Field K] [Field L] (ι : K →+* L)
structure CoefFrame where

  r : ℕ

  e : Fin r → L

  c : L →+ (Fin r → K)

  spec : ∀ y, y = ∑ k, ι (c y k) * e k

  smul : ∀ (a : K) (y : L), c (ι a * y) = a • c y
end Frame
section BC
variable {K L : Type} [Field K] [NumberField K] [StarRing K] [Field L] [NumberField L] [StarRing L] (ι : K →+* L)
structure GSDBC (S : GSD K) (S' : GSD L) where

  eG : S'.G →* S.G
  eG_surj : Function.Surjective eG

  eD : S'.D ≃ S.D
  eD_smul : ∀ (g : S'.G) (d : S'.D), eD (g • d) = eG g • eD d

  j : S.V →+ S'.V
  j_smul : ∀ (a : K) (v : S.V), j (a • v) = ι a • j v

  li : LinearIndependent L fun i => j (S.bV i)

  sp : ⊤ ≤ Submodule.span L (Set.range fun i => j (S.bV i))

  rho : ∀ (g : S'.G) (v : S.V), S'.ρ g (j v) = j (S.ρ (eG g) v)
namespace GSDBC
variable {ι} {S : GSD K} {S' : GSD L} (b : GSDBC ι S S')
theorem j_sum {α : Type} (s : Finset α) (a : α → K) (v : α → S.V) :
    b.j (∑ x ∈ s, a x • v x) = ∑ x ∈ s, ι (a x) • b.j (v x) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun x _ => b.j_smul _ _
def bas : Basis S.ιV L S'.V := Basis.mk b.li b.sp
theorem bas_apply (i : S.ιV) : b.bas i = b.j (S.bV i) := Basis.mk_apply _ _ _
theorem j_eq (v : S.V) : b.j v = ∑ i, ι (S.bV.repr v i) • b.bas i := by
  conv_lhs => rw [← S.bV.sum_repr v]
  rw [b.j_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [b.bas_apply]
theorem repr_j (v : S.V) (i : S.ιV) : b.bas.repr (b.j v) i = ι (S.bV.repr v i) := by
  rw [b.j_eq, ← b.bas.equivFun_symm_apply, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
def lift (φ : S.EqFun) : S'.EqFun :=
  ⟨fun d' => b.j ((φ : S.D → S.V) (b.eD d')), by
    intro g d
    show b.j ((φ : S.D → S.V) (b.eD (g • d))) = S'.ρ g (b.j ((φ : S.D → S.V) (b.eD d)))
    rw [b.eD_smul, φ.2 (b.eG g), b.rho]⟩
section Span
variable (F : CoefFrame ι)
def coord (k : Fin F.r) (x : S'.V) : S.V := ∑ i, (F.c (b.bas.repr x i) k) • S.bV i
theorem repr_coord (k : Fin F.r) (x : S'.V) (l : S.ιV) : S.bV.repr (b.coord F k x) l = F.c (b.bas.repr x l) k := by
  rw [coord, ← S.bV.equivFun_symm_apply, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
theorem repr_rho (g : S'.G) (x : S'.V) (l : S.ιV) :
    b.bas.repr (S'.ρ g x) l = ∑ i, b.bas.repr x i * ι (S.bV.repr (S.ρ (b.eG g) (S.bV i)) l) := by
  conv_lhs => rw [← b.bas.sum_repr x]
  rw [map_sum, map_sum, Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, b.bas_apply, b.rho, map_smul, Finsupp.smul_apply, b.repr_j, smul_eq_mul]
theorem coord_rho (k : Fin F.r) (g : S'.G) (x : S'.V) :
    b.coord F k (S'.ρ g x) = S.ρ (b.eG g) (b.coord F k x) := by
  refine S.bV.ext_elem fun l => ?_
  rw [repr_coord, repr_rho, map_sum]
  have h2 : S.ρ (b.eG g) (b.coord F k x) = ∑ i, (F.c (b.bas.repr x i) k) • S.ρ (b.eG g) (S.bV i) := by
    rw [coord, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [h2, map_sum, Finsupp.finset_sum_apply]
  simp only [Finset.sum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, F.smul, Pi.smul_apply, smul_eq_mul, mul_comm]
def coordForm (k : Fin F.r) (φ : S'.EqFun) : S.EqFun :=
  ⟨fun d => b.coord F k ((φ : S'.D → S'.V) (b.eD.symm d)), by
    intro g d
    obtain ⟨g', rfl⟩ := b.eG_surj g
    have h : b.eD.symm (b.eG g' • d) = g' • b.eD.symm d := by
      apply b.eD.injective
      rw [Equiv.apply_symm_apply, b.eD_smul, Equiv.apply_symm_apply]
    show b.coord F k ((φ : S'.D → S'.V) (b.eD.symm (b.eG g' • d))) = S.ρ (b.eG g') (b.coord F k ((φ : S'.D → S'.V) (b.eD.symm d)))
    rw [h, φ.2 g', b.coord_rho]⟩
end Span
end GSDBC
end BC
end Formalism.L2.Col


