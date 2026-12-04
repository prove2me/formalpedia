-- Prove2me | solution 1 for GlobalTheory.TraceClassRank.rankAtPlaces_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:49:54.125498+00:00
-- url     : https://prove2.me/submissions/7dec0ca4-ca59-47c0-9754-cd783ea774be

import Mathlib
import Definitions.hex_98.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelSpanOverClasses
import Definitions.hex_ea.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceLatticeLeThetaLatticeAtPlace
import Theorems.hex_e3.hex_cd.Thm_Formalism_HermitianLatticesTheory_locBasic_locS_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TraceClassRank
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open GlobalTheory.FormTies GlobalTheory.OnTies
open Formalism.HermitianLatticesTheory (localization₂)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type}
  [Group P] [Finite P] {c : OnConst}
namespace GlobalTheory.TraceClassRank
theorem _root_.solution {O : OnObj S P c} (h : LeafRankJ O) : RankAtPlaces O := fun w hw =>
  ⟨fun j => ⟨((h w hw).1 j).1, ((h w hw).1 j).2.1, Formalism.HermitianLatticesTheory.locBasic_locS_mono _ ((h w hw).1 j).2.2⟩,
    fun j => ⟨((h w hw).2 j).1, ((h w hw).2 j).2.1, Formalism.HermitianLatticesTheory.locBasic_locS_mono _ ((h w hw).2 j).2.2⟩⟩
end GlobalTheory.TraceClassRank
