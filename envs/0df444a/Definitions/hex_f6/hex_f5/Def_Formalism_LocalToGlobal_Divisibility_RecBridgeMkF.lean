-- Prove2me | Definitions.hex_f6.hex_f5.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeMkF
-- name    : Formalism_LocalToGlobal_Divisibility_RecBridgeMkF
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T04:49:16.06988+00:00
-- url     : https://prove2.me/theorems/f6f59631-3932-52cc-ae75-5c24dcd4912a
-- title:
--   Rec Bridge Mk F
-- statement:
--   Definitions and structural lemmas for Rec Bridge Mk F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridgeMkF.lean

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_c9.hex_85.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_ShiftOfColTie
import Definitions.hex_43.hex_96.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_RBNum
import Definitions.hex_d6.hex_bf.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeNum
import Definitions.hex_59.hex_67.Def_Formalism_LocalToGlobal_Divisibility_SmallTies
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_b7.hex_f5.Thm_Formalism_L2_DIV_Cons_numRecTie_record
import Theorems.hex_b3.hex_3e.Thm_Formalism_L2_DIV_Cons_shift_nuOf
import Theorems.hex_af.hex_6b.Thm_Formalism_L2_DIV_hTie_of
import Theorems.hex_01.hex_1c.Thm_Formalism_L2_DIV_hnum_of_numRecTieH
import Theorems.hex_63.hex_a8.Thm_Formalism_L2_DIV_rhs_le_record
import Theorems.hex_76.hex_a7.Thm_Formalism_L2_DIV_two_FoOfR_eq_Fo
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace Formalism.L2.DIV
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.L2.Indef
def DivisionPackageFace.ofOpen {D : D7} {L : SizeData₂ D} (Rw : DivisionRowsFace L) (C Cabs : ℝ)
    (Cp CHp : ℝ) (cf : ConvFace Rw.Bs) (Pk : IndefPkgR Rw.Am Rw.fc cf Cp CHp) (hZs : Pk.Zs = Rw.Zs)
    (hRows : HEq Pk.core.base.toIndefRows Rw.what₂)
    (wU : D.what₂.Word → (Rw.fc Pk.Zs).Dc.Mem)
    (eNu : ∀ u, (Fin ((Rw.fc Pk.Zs).Dc.a (wU u)) → D.what₂.LL) ≃ₗ[D.what₂.LL] (D.div.Nu u).V)
    (eRR : (Fin Pk.core.cols.D → D.what₂.LL) ≃ₗ[D.what₂.LL] D.div.RR.V)
    (NuC : ∀ w, Submodule (𝓞 D.what₂.LL) (Fin ((Rw.fc Pk.Zs).Dc.a w) → D.what₂.LL))
    (hNu : ∀ u, HLatTie (D.div.Nu u) (NuC (wU u)) ((Rw.fc Pk.Zs).Dc.Xc (wU u)) (eNu u))
    (hRR : HLatTie D.div.RR Pk.core.cols.RR Pk.core.cols.XE eRR)
    (hBk : ∀ u x y, D.div.Bk u (eNu u x) (eRR y) = Pk.core.cols.col.B (wU u) x y)
    (tup : Rw.Bs.Tup → D.what₂.Tup) (eV : ∀ t, (Fin ((Rw.fc Pk.Zs).Df1.nV t) → D.what₂.LL) → D.what₂.Amb (tup t))
    (brTied : (Formalism.L2.G.ServJointF.ColBrF.mk Rw.Bs (Rw.fc Pk.Zs).Df1 (Rw.fc Pk.Zs).Dc wU (fun u x => eNu u x) tup eV
      Pk.core.cols.μ).Tied)
    (Del h0 : ℕ) (lam0 C0 ce Ch Sw C1 : ℝ) (eJ : Rw.Bs.J ≃ Fin D.R.m)
    (H : ∀ u, (ofRecord D L Del h0).NumFacts (letterOf D L Del h0 u) L.Nc lam0 C0 ce Ch Sw C1)
    (inp : ∀ u, DivInputs0R Pk.core
      (RecNums.ofNum (ofRecord D L Del h0) eJ (letterOf D L Del h0 u) ((D.mem u).A.T) L.Nc lam0 C0 ce Ch Sw C1 (H u))
      (wU u) (Cons.nuOf L u (eNu u)) (sgRec L u))
    (hN : NprimeDef D L) (Z : DivX D) (hk : ∀ σ, Z.kapR σ = Pk.core.cols.κ (InfinitePlace.mk σ))
    (tH : ∀ u, NumRecTieH (ofRecord D L Del h0) L u (letterOf D L Del h0 u) ((D.mem u).A.T) Del h0)
    (hh : ∀ u, D.div.h u = hExpl6 D L Z Ch u)
    (hF : FTie L ((Rw.fc Pk.Zs).Z.num Cp CHp) eJ)
    (hC0 : 0 ≤ C) (hC1 : 50 * C0 + 10 ≤ C) (hC2 : 60 * ce ≤ C) (hCabs : 1 ≤ Cabs) (hLa : 0 ≤ L.La) :
    DivisionPackageFace Rw C Cabs where
  Cp := Cp
  CHp := CHp
  cf := cf
  Pk := Pk
  hZs := hZs
  hRows := hRows
  wU := wU
  eNu := eNu
  eRR := eRR
  NuC := NuC
  hNu := hNu
  hRR := hRR
  hBk := hBk
  tup := tup
  eV := eV
  brTied := brTied
  Pl := RPl (ofRecord D L Del h0).R
  R u := RecNums.ofNum (ofRecord D L Del h0) eJ (letterOf D L Del h0 u) ((D.mem u).A.T) L.Nc lam0 C0 ce Ch Sw C1 (H u)
  Nu u := Cons.nuOf L u (eNu u)
  inp := inp
  shift u := Cons.shift_nuOf L hN u (eNu u) (NuC (wU u)) (hNu u).lat
  hTie u := hTie_of L Z Ch u Pk.core.cols.κ _ hk
    (hnum_of_numRecTieH (ofRecord D L Del h0) eJ (letterOf D L Del h0 u) ((D.mem u).A.T) L.Nc lam0 C0 ce Ch Sw C1 (H u) L u Del h0
      (tH u)) (hh u)
  foTie := two_FoOfR_eq_Fo L Pk.core eJ hF
  rhs u := rhs_le_record (ofRecord D L Del h0) eJ (letterOf D L Del h0 u) ((D.mem u).A.T) L.Nc lam0 C0 ce Ch Sw C1 (H u) L u
    (Cons.numRecTie_record L Del h0 u) C Cabs hC0 hC1 hC2 hCabs hLa
end Formalism.L2.DIV
end


