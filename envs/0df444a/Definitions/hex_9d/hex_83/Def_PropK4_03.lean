-- Prove2me | Definitions.hex_9d.hex_83.Def_PropK4_03
-- name    : PropK4_03
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T17:34:17.54858+00:00
-- url     : https://prove2.me/theorems/9d83d595-f96d-5252-a00f-827429dc962e
-- title:
--   Gaussian propeller closure chunk 3 (wave3 propeller-children)
-- statement:
--   Chunk 3 of the upstream OAI GaussianPropeller proof closure (topo-ordered units), rewritten to import platform Definitions.Def_GaussianPropeller and prior PropK4 chunks; supports HeilmanPropeller case_k4_strict/lemma_2_1/lemma_7_1/case_k3_equality.
-- source:
--   Ported wave2 propeller-612 sandbox (v4.33.1), upstream openai-math GaussianPropeller.

import Mathlib
import Definitions.hex_c0.hex_b5.Def_PropK4_02

-- ===== LargeCertificates =====
section LargeCertificatesSec

namespace OAI

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open Metric
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal
namespace GaussianPropeller.FourCertificates
open OneCell ProbabilityBounds Mills Taylor

lemma large_0 {r x:ℝ} (hr:r∈Icc (2/5:ℝ) (161/400:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (161/400:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (1717/2000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (1717/2000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (161/400:ℝ) ≤ p (1717/2000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (1717/2000:ℝ)≤(195311/1000000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (1717/2000:ℝ)≤(1413067/1000000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (1717/2000:ℝ)≤(783641/1000000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(2/5:ℝ)) (q:=(1717/2000:ℝ)) (v:=(886943/1000000:ℝ))
    (u:=(195311/1000000:ℝ)^2*(783641/1000000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_1 {r x:ℝ} (hr:r∈Icc (161/400:ℝ) (81/200:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (81/200:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (683/800:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (683/800:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (81/200:ℝ) ≤ p (683/800:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (683/800:ℝ)≤(12289/62500:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (683/800:ℝ)≤(1409347/1000000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (683/800:ℝ)≤(783029/1000000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(161/400:ℝ)) (q:=(683/800:ℝ)) (v:=(442717/500000:ℝ))
    (u:=(12289/62500:ℝ)^2*(783029/1000000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_2 {r x:ℝ} (hr:r∈Icc (81/200:ℝ) (163/400:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (163/400:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (849/1000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (849/1000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (163/400:ℝ) ≤ p (849/1000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (849/1000:ℝ)≤(197943/1000000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (849/1000:ℝ)≤(1405629/1000000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (849/1000:ℝ)≤(391207/500000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(81/200:ℝ)) (q:=(849/1000:ℝ)) (v:=(110489/125000:ℝ))
    (u:=(197943/1000000:ℝ)^2*(391207/500000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_3 {r x:ℝ} (hr:r∈Icc (163/400:ℝ) (41/100:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (41/100:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (84423/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (84423/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (41/100:ℝ) ≤ p (84423/100000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (84423/100000:ℝ)≤(199273/1000000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (84423/100000:ℝ)≤(1401899/1000000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (84423/100000:ℝ)≤(195449/250000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(163/400:ℝ)) (q:=(84423/100000:ℝ)) (v:=(882379/1000000:ℝ))
    (u:=(199273/1000000:ℝ)^2*(195449/250000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_4 {r x:ℝ} (hr:r∈Icc (41/100:ℝ) (33/80:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (33/80:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (41973/50000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (41973/50000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (33/80:ℝ) ≤ p (41973/50000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (41973/50000:ℝ)≤(6269/31250:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (41973/50000:ℝ)≤(349543/250000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (41973/50000:ℝ)≤(97647/125000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(41/100:ℝ)) (q:=(41973/50000:ℝ)) (v:=(880833/1000000:ℝ))
    (u:=(6269/31250:ℝ)^2*(97647/125000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_5 {r x:ℝ} (hr:r∈Icc (33/80:ℝ) (83/200:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (83/200:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (83467/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (83467/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (83/200:ℝ) ≤ p (83467/100000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (83467/100000:ℝ)≤(100977/500000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (83467/100000:ℝ)≤(21788/15625:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (83467/100000:ℝ)≤(780551/1000000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(33/80:ℝ)) (q:=(83467/100000:ℝ)) (v:=(219819/250000:ℝ))
    (u:=(100977/500000:ℝ)^2*(780551/1000000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_6 {r x:ℝ} (hr:r∈Icc (83/200:ℝ) (167/400:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (167/400:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (20747/25000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (20747/25000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (167/400:ℝ) ≤ p (20747/25000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (20747/25000:ℝ)≤(101653/500000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (20747/25000:ℝ)≤(278139/200000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (20747/25000:ℝ)≤(779923/1000000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(83/200:ℝ)) (q:=(20747/25000:ℝ)) (v:=(438853/500000:ℝ))
    (u:=(101653/500000:ℝ)^2*(779923/1000000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_7 {r x:ℝ} (hr:r∈Icc (167/400:ℝ) (21/50:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (21/50:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (20627/25000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (20627/25000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (21/50:ℝ) ≤ p (20627/25000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (20627/25000:ℝ)≤(102333/500000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (20627/25000:ℝ)≤(1386953/1000000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (20627/25000:ℝ)≤(194823/250000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(167/400:ℝ)) (q:=(20627/25000:ℝ)) (v:=(219031/250000:ℝ))
    (u:=(102333/500000:ℝ)^2*(194823/250000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_8 {r x:ℝ} (hr:r∈Icc (21/50:ℝ) (169/400:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (169/400:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (41013/50000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (41013/50000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (169/400:ℝ) ≤ p (41013/50000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (41013/50000:ℝ)≤(51509/250000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (41013/50000:ℝ)≤(1383199/1000000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (41013/50000:ℝ)≤(778657/1000000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(21/50:ℝ)) (q:=(41013/50000:ℝ)) (v:=(874529/1000000:ℝ))
    (u:=(51509/250000:ℝ)^2*(778657/1000000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_9 {r x:ℝ} (hr:r∈Icc (169/400:ℝ) (17/40:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (17/40:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (10193/12500:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (10193/12500:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (17/40:ℝ) ≤ p (10193/12500:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (10193/12500:ℝ)≤(207413/1000000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (10193/12500:ℝ)≤(172431/125000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (10193/12500:ℝ)≤(38901/50000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(169/400:ℝ)) (q:=(10193/12500:ℝ)) (v:=(436461/500000:ℝ))
    (u:=(207413/1000000:ℝ)^2*(38901/50000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_10 {r x:ℝ} (hr:r∈Icc (17/40:ℝ) (171/400:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (171/400:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (81061/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (81061/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (171/400:ℝ) ≤ p (81061/100000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (81061/100000:ℝ)≤(208797/1000000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (81061/100000:ℝ)≤(343923/250000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (81061/100000:ℝ)≤(777379/1000000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(17/40:ℝ)) (q:=(81061/100000:ℝ)) (v:=(435651/500000:ℝ))
    (u:=(208797/1000000:ℝ)^2*(777379/1000000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_11 {r x:ℝ} (hr:r∈Icc (171/400:ℝ) (43/100:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (43/100:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (2518/3125:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (2518/3125:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (43/100:ℝ) ≤ p (2518/3125:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (2518/3125:ℝ)≤(210193/1000000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (2518/3125:ℝ)≤(342981/250000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (2518/3125:ℝ)≤(388367/500000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(171/400:ℝ)) (q:=(2518/3125:ℝ)) (v:=(86967/100000:ℝ))
    (u:=(210193/1000000:ℝ)^2*(388367/500000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_12 {r x:ℝ} (hr:r∈Icc (43/100:ℝ) (173/400:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (173/400:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (80091/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (80091/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (173/400:ℝ) ≤ p (80091/100000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (80091/100000:ℝ)≤(105797/500000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (80091/100000:ℝ)≤(1368159/1000000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (80091/100000:ℝ)≤(776087/1000000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(43/100:ℝ)) (q:=(80091/100000:ℝ)) (v:=(34721/40000:ℝ))
    (u:=(105797/500000:ℝ)^2*(776087/1000000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_13 {r x:ℝ} (hr:r∈Icc (173/400:ℝ) (87/200:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (87/200:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (15921/20000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (15921/20000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (87/200:ℝ) ≤ p (15921/20000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (15921/20000:ℝ)≤(53251/250000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (15921/20000:ℝ)≤(1364389/1000000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (15921/20000:ℝ)≤(193859/250000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(173/400:ℝ)) (q:=(15921/20000:ℝ)) (v:=(866367/1000000:ℝ))
    (u:=(53251/250000:ℝ)^2*(193859/250000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_14 {r x:ℝ} (hr:r∈Icc (87/200:ℝ) (7/16:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (7/16:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (39559/50000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (39559/50000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (7/16:ℝ) ≤ p (39559/50000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (39559/50000:ℝ)≤(107211/500000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (39559/50000:ℝ)≤(272123/200000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (39559/50000:ℝ)≤(387391/500000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(87/200:ℝ)) (q:=(39559/50000:ℝ)) (v:=(864697/1000000:ℝ))
    (u:=(107211/500000:ℝ)^2*(387391/500000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_15 {r x:ℝ} (hr:r∈Icc (7/16:ℝ) (11/25:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (11/25:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (78631/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (78631/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (11/25:ℝ) ≤ p (78631/100000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (78631/100000:ℝ)≤(43169/200000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (78631/100000:ℝ)≤(339211/250000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (78631/100000:ℝ)≤(387063/500000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(7/16:ℝ)) (q:=(78631/100000:ℝ)) (v:=(431507/500000:ℝ))
    (u:=(43169/200000:ℝ)^2*(387063/500000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_16 {r x:ℝ} (hr:r∈Icc (11/25:ℝ) (177/400:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (177/400:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (39071/50000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (39071/50000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (177/400:ℝ) ≤ p (39071/50000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (39071/50000:ℝ)≤(679/3125:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (39071/50000:ℝ)≤(67653/50000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (39071/50000:ℝ)≤(96683/125000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(11/25:ℝ)) (q:=(39071/50000:ℝ)) (v:=(861317/1000000:ℝ))
    (u:=(679/3125:ℝ)^2*(96683/125000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_17 {r x:ℝ} (hr:r∈Icc (177/400:ℝ) (89/200:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (89/200:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (19413/25000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (19413/25000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (89/200:ℝ) ≤ p (19413/25000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (19413/25000:ℝ)≤(54681/250000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (19413/25000:ℝ)≤(168659/125000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (19413/25000:ℝ)≤(772799/1000000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(177/400:ℝ)) (q:=(19413/25000:ℝ)) (v:=(107451/125000:ℝ))
    (u:=(54681/250000:ℝ)^2*(772799/1000000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_18 {r x:ℝ} (hr:r∈Icc (89/200:ℝ) (179/400:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (179/400:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (38581/50000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (38581/50000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (179/400:ℝ) ≤ p (38581/50000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (38581/50000:ℝ)≤(55043/250000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (38581/50000:ℝ)≤(84093/62500:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (38581/50000:ℝ)≤(772133/1000000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(89/200:ℝ)) (q:=(38581/50000:ℝ)) (v:=(171577/200000:ℝ))
    (u:=(55043/250000:ℝ)^2*(772133/1000000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_19 {r x:ℝ} (hr:r∈Icc (179/400:ℝ) (9/20:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (9/20:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (7667/10000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (7667/10000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (9/20:ℝ) ≤ p (7667/10000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (7667/10000:ℝ)≤(3463/15625:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (7667/10000:ℝ)≤(1341691/1000000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (7667/10000:ℝ)≤(771461/1000000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(179/400:ℝ)) (q:=(7667/10000:ℝ)) (v:=(17123/20000:ℝ))
    (u:=(3463/15625:ℝ)^2*(771461/1000000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_20 {r x:ℝ} (hr:r∈Icc (9/20:ℝ) (181/400:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (181/400:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (38089/50000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (38089/50000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (181/400:ℝ) ≤ p (38089/50000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (38089/50000:ℝ)≤(111549/500000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (38089/50000:ℝ)≤(668949/500000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (38089/50000:ℝ)≤(192697/250000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(9/20:ℝ)) (q:=(38089/50000:ℝ)) (v:=(854401/1000000:ℝ))
    (u:=(111549/500000:ℝ)^2*(192697/250000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_21 {r x:ℝ} (hr:r∈Icc (181/400:ℝ) (91/200:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (91/200:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (15137/20000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (15137/20000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (91/200:ℝ) ≤ p (15137/20000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (15137/20000:ℝ)≤(56143/250000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (15137/20000:ℝ)≤(13341/10000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (15137/20000:ℝ)≤(77011/100000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(181/400:ℝ)) (q:=(15137/20000:ℝ)) (v:=(852639/1000000:ℝ))
    (u:=(56143/250000:ℝ)^2*(77011/100000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_22 {r x:ℝ} (hr:r∈Icc (91/200:ℝ) (183/400:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (183/400:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (75191/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (75191/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (183/400:ℝ) ≤ p (75191/100000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (75191/100000:ℝ)≤(45211/200000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (75191/100000:ℝ)≤(665149/500000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (75191/100000:ℝ)≤(769429/1000000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(91/200:ℝ)) (q:=(75191/100000:ℝ)) (v:=(850863/1000000:ℝ))
    (u:=(45211/200000:ℝ)^2*(769429/1000000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_23 {r x:ℝ} (hr:r∈Icc (183/400:ℝ) (23/50:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (23/50:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (9337/12500:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (9337/12500:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (23/50:ℝ) ≤ p (9337/12500:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (9337/12500:ℝ)≤(113773/500000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (9337/12500:ℝ)≤(1326491/1000000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (9337/12500:ℝ)≤(768743/1000000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(183/400:ℝ)) (q:=(9337/12500:ℝ)) (v:=(424537/500000:ℝ))
    (u:=(113773/500000:ℝ)^2*(768743/1000000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_24 {r x:ℝ} (hr:r∈Icc (23/50:ℝ) (37/80:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (37/80:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (371/500:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (371/500:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (37/80:ℝ) ≤ p (371/500:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (371/500:ℝ)≤(114523/500000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (371/500:ℝ)≤(33067/25000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (371/500:ℝ)≤(384027/500000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(23/50:ℝ)) (q:=(371/500:ℝ)) (v:=(847271/1000000:ℝ))
    (u:=(114523/500000:ℝ)^2*(384027/500000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

end GaussianPropeller.FourCertificates

end OAI
end LargeCertificatesSec

-- ===== LossCertificates =====
section LossCertificatesSec

namespace OAI

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open Metric
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal
namespace GaussianPropeller.FourCertificates
open OneCell ProbabilityBounds Mills Taylor

lemma large_25 {r x:ℝ} (hr:r∈Icc (37/80:ℝ) (93/200:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (93/200:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (73703/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (73703/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (93/200:ℝ) ≤ p (73703/100000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (73703/100000:ℝ)≤(46111/200000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (73703/100000:ℝ)≤(263773/200000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (73703/100000:ℝ)≤(383681/500000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(37/80:ℝ)) (q:=(73703/100000:ℝ)) (v:=(422727/500000:ℝ))
    (u:=(46111/200000:ℝ)^2*(383681/500000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_26 {r x:ℝ} (hr:r∈Icc (93/200:ℝ) (187/400:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (187/400:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (36603/50000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (36603/50000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (187/400:ℝ) ≤ p (36603/50000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (36603/50000:ℝ)≤(58017/250000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (36603/50000:ℝ)≤(657527/500000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (36603/50000:ℝ)≤(766669/1000000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(93/200:ℝ)) (q:=(36603/50000:ℝ)) (v:=(105453/125000:ℝ))
    (u:=(58017/250000:ℝ)^2*(766669/1000000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_27 {r x:ℝ} (hr:r∈Icc (187/400:ℝ) (47/100:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (47/100:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (18177/25000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (18177/25000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (47/100:ℝ) ≤ p (18177/25000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (18177/25000:ℝ)≤(233591/1000000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (18177/25000:ℝ)≤(655619/500000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (18177/25000:ℝ)≤(765971/1000000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(187/400:ℝ)) (q:=(18177/25000:ℝ)) (v:=(841779/1000000:ℝ))
    (u:=(233591/1000000:ℝ)^2*(765971/1000000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_28 {r x:ℝ} (hr:r∈Icc (47/100:ℝ) (189/400:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (189/400:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (4513/6250:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (4513/6250:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (189/400:ℝ) ≤ p (4513/6250:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (4513/6250:ℝ)≤(1881/8000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (4513/6250:ℝ)≤(130741/100000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (4513/6250:ℝ)≤(765267/1000000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(47/100:ℝ)) (q:=(4513/6250:ℝ)) (v:=(839921/1000000:ℝ))
    (u:=(1881/8000:ℝ)^2*(765267/1000000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_29 {r x:ℝ} (hr:r∈Icc (189/400:ℝ) (19/40:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (19/40:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (17927/25000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (17927/25000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (19/40:ℝ) ≤ p (17927/25000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (17927/25000:ℝ)≤(47333/200000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (17927/25000:ℝ)≤(651793/500000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (17927/25000:ℝ)≤(382281/500000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(189/400:ℝ)) (q:=(17927/25000:ℝ)) (v:=(838049/1000000:ℝ))
    (u:=(47333/200000:ℝ)^2*(382281/500000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_30 {r x:ℝ} (hr:r∈Icc (19/40:ℝ) (191/400:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (191/400:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (8901/12500:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (8901/12500:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (191/400:ℝ) ≤ p (8901/12500:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (8901/12500:ℝ)≤(23821/100000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (8901/12500:ℝ)≤(649883/500000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (8901/12500:ℝ)≤(152771/200000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(19/40:ℝ)) (q:=(8901/12500:ℝ)) (v:=(418081/500000:ℝ))
    (u:=(23821/100000:ℝ)^2*(152771/200000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_31 {r x:ℝ} (hr:r∈Icc (191/400:ℝ) (12/25:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (12/25:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (35353/50000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (35353/50000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (12/25:ℝ) ≤ p (35353/50000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (35353/50000:ℝ)≤(239767/1000000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (35353/50000:ℝ)≤(1295933/1000000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (35353/50000:ℝ)≤(38157/50000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(191/400:ℝ)) (q:=(35353/50000:ℝ)) (v:=(417131/500000:ℝ))
    (u:=(239767/1000000:ℝ)^2*(38157/50000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_32 {r x:ℝ} (hr:r∈Icc (12/25:ℝ) (193/400:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (193/400:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (70203/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (70203/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (193/400:ℝ) ≤ p (70203/100000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (70203/100000:ℝ)≤(241333/1000000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (70203/100000:ℝ)≤(1292097/1000000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (70203/100000:ℝ)≤(95303/125000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(12/25:ℝ)) (q:=(70203/100000:ℝ)) (v:=(832347/1000000:ℝ))
    (u:=(241333/1000000:ℝ)^2*(95303/125000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_33 {r x:ℝ} (hr:r∈Icc (193/400:ℝ) (97/200:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (97/200:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (697/1000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (697/1000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (97/200:ℝ) ≤ p (697/1000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (697/1000:ℝ)≤(30363/125000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (697/1000:ℝ)≤(161033/125000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (697/1000:ℝ)≤(152341/200000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(193/400:ℝ)) (q:=(697/1000:ℝ)) (v:=(830417/1000000:ℝ))
    (u:=(30363/125000:ℝ)^2*(152341/200000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_34 {r x:ℝ} (hr:r∈Icc (97/200:ℝ) (39/80:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (39/80:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (17299/25000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (17299/25000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (39/80:ℝ) ≤ p (17299/25000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (17299/25000:ℝ)≤(61121/250000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (17299/25000:ℝ)≤(321107/250000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (17299/25000:ℝ)≤(760983/1000000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(97/200:ℝ)) (q:=(17299/25000:ℝ)) (v:=(828473/1000000:ℝ))
    (u:=(61121/250000:ℝ)^2*(760983/1000000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_35 {r x:ℝ} (hr:r∈Icc (39/80:ℝ) (49/100:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (49/100:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (68691/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (68691/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (49/100:ℝ) ≤ p (68691/100000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (68691/100000:ℝ)≤(30759/125000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (68691/100000:ℝ)≤(1280587/1000000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (68691/100000:ℝ)≤(11879/15625:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(39/80:ℝ)) (q:=(68691/100000:ℝ)) (v:=(413257/500000:ℝ))
    (u:=(30759/125000:ℝ)^2*(11879/15625:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_36 {r x:ℝ} (hr:r∈Icc (49/100:ℝ) (197/400:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (197/400:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (13637/20000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (13637/20000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (197/400:ℝ) ≤ p (13637/20000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (13637/20000:ℝ)≤(247669/1000000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (13637/20000:ℝ)≤(638371/500000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (13637/20000:ℝ)≤(189881/250000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(49/100:ℝ)) (q:=(13637/20000:ℝ)) (v:=(824541/1000000:ℝ))
    (u:=(247669/1000000:ℝ)^2*(189881/250000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_37 {r x:ℝ} (hr:r∈Icc (197/400:ℝ) (99/200:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (99/200:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (67679/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (67679/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (99/200:ℝ) ≤ p (67679/100000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (67679/100000:ℝ)≤(31159/125000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (67679/100000:ℝ)≤(636451/500000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (67679/100000:ℝ)≤(758793/1000000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(197/400:ℝ)) (q:=(67679/100000:ℝ)) (v:=(102819/125000:ℝ))
    (u:=(31159/125000:ℝ)^2*(758793/1000000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_38 {r x:ℝ} (hr:r∈Icc (99/200:ℝ) (199/400:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (199/400:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (67171/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (67171/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (199/400:ℝ) ≤ p (67171/100000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (67171/100000:ℝ)≤(250887/1000000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (67171/100000:ℝ)≤(1269049/1000000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (67171/100000:ℝ)≤(758053/1000000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(99/200:ℝ)) (q:=(67171/100000:ℝ)) (v:=(820549/1000000:ℝ))
    (u:=(250887/1000000:ℝ)^2*(758053/1000000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_39 {r x:ℝ} (hr:r∈Icc (199/400:ℝ) (1/2:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (1/2:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (66663/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (66663/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (1/2:ℝ) ≤ p (66663/100000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (66663/100000:ℝ)≤(252507/1000000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (66663/100000:ℝ)≤(1265201/1000000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (66663/100000:ℝ)≤(757313/1000000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(199/400:ℝ)) (q:=(66663/100000:ℝ)) (v:=(818531/1000000:ℝ))
    (u:=(252507/1000000:ℝ)^2*(757313/1000000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_40 {r x:ℝ} (hr:r∈Icc (1/2:ℝ) (201/400:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (201/400:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (33077/50000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (33077/50000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (201/400:ℝ) ≤ p (33077/50000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (33077/50000:ℝ)≤(31767/125000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (33077/50000:ℝ)≤(315337/250000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (33077/50000:ℝ)≤(756567/1000000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(1/2:ℝ)) (q:=(33077/50000:ℝ)) (v:=(816497/1000000:ℝ))
    (u:=(31767/125000:ℝ)^2*(756567/1000000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_41 {r x:ℝ} (hr:r∈Icc (201/400:ℝ) (101/200:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (101/200:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (16411/25000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (16411/25000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (101/200:ℝ) ≤ p (16411/25000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (16411/25000:ℝ)≤(255773/1000000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (16411/25000:ℝ)≤(314373/250000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (16411/25000:ℝ)≤(755819/1000000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(201/400:ℝ)) (q:=(16411/25000:ℝ)) (v:=(50903/62500:ℝ))
    (u:=(255773/1000000:ℝ)^2*(755819/1000000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_42 {r x:ℝ} (hr:r∈Icc (101/200:ℝ) (203/400:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (203/400:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (65133/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (65133/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (203/400:ℝ) ≤ p (65133/100000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (65133/100000:ℝ)≤(257419/1000000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (65133/100000:ℝ)≤(19588/15625:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (65133/100000:ℝ)≤(377533/500000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(101/200:ℝ)) (q:=(65133/100000:ℝ)) (v:=(25387/31250:ℝ))
    (u:=(257419/1000000:ℝ)^2*(377533/500000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_43 {r x:ℝ} (hr:r∈Icc (203/400:ℝ) (51/100:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (51/100:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (32311/50000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (32311/50000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (51/100:ℝ) ≤ p (32311/50000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (32311/50000:ℝ)≤(259071/1000000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (32311/50000:ℝ)≤(78111/62500:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (32311/50000:ℝ)≤(75431/100000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(203/400:ℝ)) (q:=(32311/50000:ℝ)) (v:=(12661/15625:ℝ))
    (u:=(259071/1000000:ℝ)^2*(75431/100000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_44 {r x:ℝ} (hr:r∈Icc (51/100:ℝ) (41/80:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (41/80:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (64109/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (64109/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (41/80:ℝ) ≤ p (64109/100000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (64109/100000:ℝ)≤(52147/200000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (64109/100000:ℝ)≤(1245909/1000000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (64109/100000:ℝ)≤(15071/20000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(51/100:ℝ)) (q:=(64109/100000:ℝ)) (v:=(50513/62500:ℝ))
    (u:=(52147/200000:ℝ)^2*(15071/20000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_45 {r x:ℝ} (hr:r∈Icc (41/80:ℝ) (103/200:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (103/200:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (15899/25000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (15899/25000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (103/200:ℝ) ≤ p (15899/25000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (15899/25000:ℝ)≤(65601/250000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (15899/25000:ℝ)≤(621023/500000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (15899/25000:ℝ)≤(752787/1000000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(41/80:ℝ)) (q:=(15899/25000:ℝ)) (v:=(806097/1000000:ℝ))
    (u:=(65601/250000:ℝ)^2*(752787/1000000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_46 {r x:ℝ} (hr:r∈Icc (103/200:ℝ) (207/400:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (207/400:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (31541/50000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (31541/50000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (207/400:ℝ) ≤ p (31541/50000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (31541/50000:ℝ)≤(132041/500000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (31541/50000:ℝ)≤(1238179/1000000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (31541/50000:ℝ)≤(37601/50000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(103/200:ℝ)) (q:=(31541/50000:ℝ)) (v:=(80397/100000:ℝ))
    (u:=(132041/500000:ℝ)^2*(37601/50000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_47 {r x:ℝ} (hr:r∈Icc (207/400:ℝ) (13/25:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (13/25:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (62567/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (62567/100000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (13/25:ℝ) ≤ p (62567/100000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (62567/100000:ℝ)≤(33221/125000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (62567/100000:ℝ)≤(1234309/1000000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (62567/100000:ℝ)≤(751249/1000000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(207/400:ℝ)) (q:=(62567/100000:ℝ)) (v:=(801827/1000000:ℝ))
    (u:=(33221/125000:ℝ)^2*(751249/1000000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_48 {r x:ℝ} (hr:r∈Icc (13/25:ℝ) (209/400:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (209/400:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (15513/25000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (15513/25000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (209/400:ℝ) ≤ p (15513/25000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (15513/25000:ℝ)≤(13373/50000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (15513/25000:ℝ)≤(615221/500000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (15513/25000:ℝ)≤(375237/500000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(13/25:ℝ)) (q:=(15513/25000:ℝ)) (v:=(799667/1000000:ℝ))
    (u:=(13373/50000:ℝ)^2*(375237/500000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_49 {r x:ℝ} (hr:r∈Icc (209/400:ℝ) (21/40:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_contra hn
  have hP : p x ≤ large (21/40:ℝ) := (le_of_not_gt hn).trans (large_mono (by change 0≤r; linarith only [hr.1]) (by norm_num) hr.2)
  have hj : 0≤J 12 (12307/20000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hj' : 0≤J 13 (12307/20000:ℝ) := by norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hpL : large (21/40:ℝ) ≤ p (12307/20000:ℝ) := by
    apply le_trans ?_ (p_taylor_lower (by norm_num) 6 hj)
    norm_num [large,J,Finset.sum_range_succ,Nat.factorial]
  have hpU : p (12307/20000:ℝ)≤(67291/250000:ℝ) := by
    apply le_trans (p_taylor_upper (by norm_num) 6 hj')
    norm_num [J,Finset.sum_range_succ,Nat.factorial]
  have hla : lambda (12307/20000:ℝ)≤(245313/200000:ℝ) := by
    apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj
    norm_num [E,J,Finset.sum_range_succ,Nat.factorial]
  have hg : G (12307/20000:ℝ)≤(149939/200000:ℝ) := G_upper_of_lambda (by norm_num) hla (by norm_num)
  exact loss_row (lo:=(209/400:ℝ)) (q:=(12307/20000:ℝ)) (v:=(797491/1000000:ℝ))
    (u:=(67291/250000:ℝ)^2*(149939/200000:ℝ)) (by norm_num) hr.1 hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loss_bound (by norm_num) hpU hg) (hP.trans hpL) hl

lemma large_of_loss {r x:ℝ} (hr:r∈Icc (2/5:ℝ) (21/40:ℝ)) (hx:0≤x)
    (hl:(9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : large r < p x := by
  by_cases h0 : r≤(161/400:ℝ)
  · exact large_0 ⟨by linarith only [hr.1],h0⟩ hx hl
  by_cases h1 : r≤(81/200:ℝ)
  · exact large_1 ⟨by linarith only [h0],h1⟩ hx hl
  by_cases h2 : r≤(163/400:ℝ)
  · exact large_2 ⟨by linarith only [h1],h2⟩ hx hl
  by_cases h3 : r≤(41/100:ℝ)
  · exact large_3 ⟨by linarith only [h2],h3⟩ hx hl
  by_cases h4 : r≤(33/80:ℝ)
  · exact large_4 ⟨by linarith only [h3],h4⟩ hx hl
  by_cases h5 : r≤(83/200:ℝ)
  · exact large_5 ⟨by linarith only [h4],h5⟩ hx hl
  by_cases h6 : r≤(167/400:ℝ)
  · exact large_6 ⟨by linarith only [h5],h6⟩ hx hl
  by_cases h7 : r≤(21/50:ℝ)
  · exact large_7 ⟨by linarith only [h6],h7⟩ hx hl
  by_cases h8 : r≤(169/400:ℝ)
  · exact large_8 ⟨by linarith only [h7],h8⟩ hx hl
  by_cases h9 : r≤(17/40:ℝ)
  · exact large_9 ⟨by linarith only [h8],h9⟩ hx hl
  by_cases h10 : r≤(171/400:ℝ)
  · exact large_10 ⟨by linarith only [h9],h10⟩ hx hl
  by_cases h11 : r≤(43/100:ℝ)
  · exact large_11 ⟨by linarith only [h10],h11⟩ hx hl
  by_cases h12 : r≤(173/400:ℝ)
  · exact large_12 ⟨by linarith only [h11],h12⟩ hx hl
  by_cases h13 : r≤(87/200:ℝ)
  · exact large_13 ⟨by linarith only [h12],h13⟩ hx hl
  by_cases h14 : r≤(7/16:ℝ)
  · exact large_14 ⟨by linarith only [h13],h14⟩ hx hl
  by_cases h15 : r≤(11/25:ℝ)
  · exact large_15 ⟨by linarith only [h14],h15⟩ hx hl
  by_cases h16 : r≤(177/400:ℝ)
  · exact large_16 ⟨by linarith only [h15],h16⟩ hx hl
  by_cases h17 : r≤(89/200:ℝ)
  · exact large_17 ⟨by linarith only [h16],h17⟩ hx hl
  by_cases h18 : r≤(179/400:ℝ)
  · exact large_18 ⟨by linarith only [h17],h18⟩ hx hl
  by_cases h19 : r≤(9/20:ℝ)
  · exact large_19 ⟨by linarith only [h18],h19⟩ hx hl
  by_cases h20 : r≤(181/400:ℝ)
  · exact large_20 ⟨by linarith only [h19],h20⟩ hx hl
  by_cases h21 : r≤(91/200:ℝ)
  · exact large_21 ⟨by linarith only [h20],h21⟩ hx hl
  by_cases h22 : r≤(183/400:ℝ)
  · exact large_22 ⟨by linarith only [h21],h22⟩ hx hl
  by_cases h23 : r≤(23/50:ℝ)
  · exact large_23 ⟨by linarith only [h22],h23⟩ hx hl
  by_cases h24 : r≤(37/80:ℝ)
  · exact large_24 ⟨by linarith only [h23],h24⟩ hx hl
  by_cases h25 : r≤(93/200:ℝ)
  · exact large_25 ⟨by linarith only [h24],h25⟩ hx hl
  by_cases h26 : r≤(187/400:ℝ)
  · exact large_26 ⟨by linarith only [h25],h26⟩ hx hl
  by_cases h27 : r≤(47/100:ℝ)
  · exact large_27 ⟨by linarith only [h26],h27⟩ hx hl
  by_cases h28 : r≤(189/400:ℝ)
  · exact large_28 ⟨by linarith only [h27],h28⟩ hx hl
  by_cases h29 : r≤(19/40:ℝ)
  · exact large_29 ⟨by linarith only [h28],h29⟩ hx hl
  by_cases h30 : r≤(191/400:ℝ)
  · exact large_30 ⟨by linarith only [h29],h30⟩ hx hl
  by_cases h31 : r≤(12/25:ℝ)
  · exact large_31 ⟨by linarith only [h30],h31⟩ hx hl
  by_cases h32 : r≤(193/400:ℝ)
  · exact large_32 ⟨by linarith only [h31],h32⟩ hx hl
  by_cases h33 : r≤(97/200:ℝ)
  · exact large_33 ⟨by linarith only [h32],h33⟩ hx hl
  by_cases h34 : r≤(39/80:ℝ)
  · exact large_34 ⟨by linarith only [h33],h34⟩ hx hl
  by_cases h35 : r≤(49/100:ℝ)
  · exact large_35 ⟨by linarith only [h34],h35⟩ hx hl
  by_cases h36 : r≤(197/400:ℝ)
  · exact large_36 ⟨by linarith only [h35],h36⟩ hx hl
  by_cases h37 : r≤(99/200:ℝ)
  · exact large_37 ⟨by linarith only [h36],h37⟩ hx hl
  by_cases h38 : r≤(199/400:ℝ)
  · exact large_38 ⟨by linarith only [h37],h38⟩ hx hl
  by_cases h39 : r≤(1/2:ℝ)
  · exact large_39 ⟨by linarith only [h38],h39⟩ hx hl
  by_cases h40 : r≤(201/400:ℝ)
  · exact large_40 ⟨by linarith only [h39],h40⟩ hx hl
  by_cases h41 : r≤(101/200:ℝ)
  · exact large_41 ⟨by linarith only [h40],h41⟩ hx hl
  by_cases h42 : r≤(203/400:ℝ)
  · exact large_42 ⟨by linarith only [h41],h42⟩ hx hl
  by_cases h43 : r≤(51/100:ℝ)
  · exact large_43 ⟨by linarith only [h42],h43⟩ hx hl
  by_cases h44 : r≤(41/80:ℝ)
  · exact large_44 ⟨by linarith only [h43],h44⟩ hx hl
  by_cases h45 : r≤(103/200:ℝ)
  · exact large_45 ⟨by linarith only [h44],h45⟩ hx hl
  by_cases h46 : r≤(207/400:ℝ)
  · exact large_46 ⟨by linarith only [h45],h46⟩ hx hl
  by_cases h47 : r≤(13/25:ℝ)
  · exact large_47 ⟨by linarith only [h46],h47⟩ hx hl
  by_cases h48 : r≤(209/400:ℝ)
  · exact large_48 ⟨by linarith only [h47],h48⟩ hx hl
  exact large_49 ⟨by linarith only [h48],hr.2⟩ hx hl

end GaussianPropeller.FourCertificates

end OAI
end LossCertificatesSec

-- ===== CapCertificates =====
section CapCertificatesSec

namespace OAI

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open Metric
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace GaussianPropeller.FourCertificates
noncomputable def affine (r:ℝ) := (108/125:ℝ)*r^2+(143/5000:ℝ)

lemma cap_envelope {r P F:ℝ} (_hP:P≤1/2) (hF:F≤1/2)
    (hcap:r≤(8/3:ℝ)*P*(1-P)) (hpoly:(8/3:ℝ)*F*(1-F)≤r) : F≤P := by
  by_contra hn
  have hd : 0<F-P := sub_pos.mpr (lt_of_not_ge hn)
  have he : 0<(F-P)*(1-P-F) := mul_pos hd (by linarith only [hd,hF])
  nlinarith only [he,hcap,hpoly]

lemma affine_cap_poly_0 {r:ℝ} (hr:r∈Icc (39/250:ℝ) (617/1500:ℝ)) :
    (8/3:ℝ)*affine r*(1-affine r)≤r := by
  have hl : 0≤r-(39/250:ℝ) := sub_nonneg.mpr hr.1
  have hu : 0≤(617/1500:ℝ)-r := sub_nonneg.mpr hr.2
  have he : r-(8/3:ℝ)*affine r*(1-affine r)-(1/10000000:ℝ) =
    (2391277896991494/336213480015625:ℝ)*(r-(39/250:ℝ))^0*((617/1500:ℝ)-r)^4 + (16684638404902488/336213480015625:ℝ)*(r-(39/250:ℝ))^1*((617/1500:ℝ)-r)^3 + (26003061476182116/336213480015625:ℝ)*(r-(39/250:ℝ))^2*((617/1500:ℝ)-r)^2 + (13152961928422872/336213480015625:ℝ)*(r-(39/250:ℝ))^3*((617/1500:ℝ)-r)^1 + (2112546341425734/336213480015625:ℝ)*(r-(39/250:ℝ))^4*((617/1500:ℝ)-r)^0 := by unfold affine; ring
  have hp : 0≤r-(8/3:ℝ)*affine r*(1-affine r)-(1/10000000:ℝ) := by rw [he]; positivity
  linarith only [hp]

lemma affine_cap_poly_1 {r:ℝ} (hr:r∈Icc (617/1500:ℝ) (539/1000:ℝ)) :
    (8/3:ℝ)*affine r*(1-affine r)≤r := by
  have hl : 0≤r-(617/1500:ℝ) := sub_nonneg.mpr hr.1
  have hu : 0≤(539/1000:ℝ)-r := sub_nonneg.mpr hr.2
  have he : r-(8/3:ℝ)*affine r*(1-affine r)-(1/10000000:ℝ) =
    (33800741462811744/336213480015625:ℝ)*(r-(617/1500:ℝ))^0*((539/1000:ℝ)-r)^4 + (97580753349487488/336213480015625:ℝ)*(r-(617/1500:ℝ))^1*((539/1000:ℝ)-r)^3 + (86815626229463616/336213480015625:ℝ)*(r-(617/1500:ℝ))^2*((539/1000:ℝ)-r)^2 + (24717526517503872/336213480015625:ℝ)*(r-(617/1500:ℝ))^3*((539/1000:ℝ)-r)^1 + (2351197555989984/336213480015625:ℝ)*(r-(617/1500:ℝ))^4*((539/1000:ℝ)-r)^0 := by unfold affine; ring
  have hp : 0≤r-(8/3:ℝ)*affine r*(1-affine r)-(1/10000000:ℝ) := by rw [he]; positivity
  linarith only [hp]

lemma affine_cap_poly_2 {r:ℝ} (hr:r∈Icc (539/1000:ℝ) (6851/12000:ℝ)) :
    (8/3:ℝ)*affine r*(1-affine r)≤r := by
  have hl : 0≤r-(539/1000:ℝ) := sub_nonneg.mpr hr.1
  have hu : 0≤(6851/12000:ℝ)-r := sub_nonneg.mpr hr.2
  have he : r-(8/3:ℝ)*affine r*(1-affine r)-(1/10000000:ℝ) =
    (601906574333435904/336213480015625:ℝ)*(r-(539/1000:ℝ))^0*((6851/12000:ℝ)-r)^4 + (1427611174546931712/336213480015625:ℝ)*(r-(539/1000:ℝ))^1*((6851/12000:ℝ)-r)^3 + (1099717789846450176/336213480015625:ℝ)*(r-(539/1000:ℝ))^2*((6851/12000:ℝ)-r)^2 + (369439192509401088/336213480015625:ℝ)*(r-(539/1000:ℝ))^3*((6851/12000:ℝ)-r)^1 + (96095288257720704/336213480015625:ℝ)*(r-(539/1000:ℝ))^4*((6851/12000:ℝ)-r)^0 := by unfold affine; ring
  have hp : 0≤r-(8/3:ℝ)*affine r*(1-affine r)-(1/10000000:ℝ) := by rw [he]; positivity
  linarith only [hp]

lemma affine_cap_poly_3 {r:ℝ} (hr:r∈Icc (6851/12000:ℝ) (3617/6000:ℝ)) :
    (8/3:ℝ)*affine r*(1-affine r)≤r := by
  have hl : 0≤r-(6851/12000:ℝ) := sub_nonneg.mpr hr.1
  have hu : 0≤(3617/6000:ℝ)-r := sub_nonneg.mpr hr.2
  have he : r-(8/3:ℝ)*affine r*(1-affine r)-(1/10000000:ℝ) =
    (96095288257720704/336213480015625:ℝ)*(r-(6851/12000:ℝ))^0*((3617/6000:ℝ)-r)^4 + (399323113552364544/336213480015625:ℝ)*(r-(6851/12000:ℝ))^1*((3617/6000:ℝ)-r)^3 + (1189369552975340544/336213480015625:ℝ)*(r-(6851/12000:ℝ))^2*((3617/6000:ℝ)-r)^2 + (1613038898973118464/336213480015625:ℝ)*(r-(6851/12000:ℝ))^3*((3617/6000:ℝ)-r)^1 + (727566456673695744/336213480015625:ℝ)*(r-(6851/12000:ℝ))^4*((3617/6000:ℝ)-r)^0 := by unfold affine; ring
  have hp : 0≤r-(8/3:ℝ)*affine r*(1-affine r)-(1/10000000:ℝ) := by rw [he]; positivity
  linarith only [hp]

lemma affine_cap_poly_4 {r:ℝ} (hr:r∈Icc (3617/6000:ℝ) (2/3:ℝ)) :
    (8/3:ℝ)*affine r*(1-affine r)≤r := by
  have hl : 0≤r-(3617/6000:ℝ) := sub_nonneg.mpr hr.1
  have hu : 0≤(2/3:ℝ)-r := sub_nonneg.mpr hr.2
  have he : r-(8/3:ℝ)*affine r*(1-affine r)-(1/10000000:ℝ) =
    (45472903542105984/336213480015625:ℝ)*(r-(3617/6000:ℝ))^0*((2/3:ℝ)-r)^4 + (2752359841069056/2689707840125:ℝ)*(r-(3617/6000:ℝ))^1*((2/3:ℝ)-r)^3 + (300227333815296/107588313605:ℝ)*(r-(3617/6000:ℝ))^2*((2/3:ℝ)-r)^2 + (67293444556800/21517662721:ℝ)*(r-(3617/6000:ℝ))^3*((2/3:ℝ)-r)^1 + (26399424960000/21517662721:ℝ)*(r-(3617/6000:ℝ))^4*((2/3:ℝ)-r)^0 := by unfold affine; ring
  have hp : 0≤r-(8/3:ℝ)*affine r*(1-affine r)-(1/10000000:ℝ) := by rw [he]; positivity
  linarith only [hp]

lemma affine_from_cap {r P:ℝ} (hr:r∈Icc (39/250:ℝ) (2/3:ℝ)) (hP:P≤1/2)
    (hcap:r≤(8/3:ℝ)*P*(1-P)) : affine r≤P := by
  have hr0 : 0≤r := by linarith only [hr.1]
  have h2 : r^2≤(2/3:ℝ)^2 := (sq_le_sq₀ hr0 (by norm_num)).mpr hr.2
  have h4 : r^4≤(2/3:ℝ)^4 := pow_le_pow_left₀ hr0 hr.2 4
  apply cap_envelope hP (by unfold affine; nlinarith only [h2,h4]) hcap

  by_cases h0 : r≤(617/1500:ℝ)
  · exact affine_cap_poly_0 ⟨by linarith only [hr.1],h0⟩
  by_cases h1 : r≤(539/1000:ℝ)
  · exact affine_cap_poly_1 ⟨by linarith only [h0],h1⟩
  by_cases h2 : r≤(6851/12000:ℝ)
  · exact affine_cap_poly_2 ⟨by linarith only [h1],h2⟩
  by_cases h3 : r≤(3617/6000:ℝ)
  · exact affine_cap_poly_3 ⟨by linarith only [h2],h3⟩
  exact affine_cap_poly_4 ⟨by linarith only [h3],hr.2⟩

lemma quartic_cap_poly_0 {r:ℝ} (hr:r∈Icc (79/200:ℝ) (637/1200:ℝ)) :
    (8/3:ℝ)*quartic r*(1-quartic r)≤r := by
  have hl : 0≤r-(79/200:ℝ) := sub_nonneg.mpr hr.1
  have hu : 0≤(637/1200:ℝ)-r := sub_nonneg.mpr hr.2
  have he : r-(8/3:ℝ)*quartic r*(1-quartic r)-(1/10000000:ℝ) =
    (52024221825751854618624/12457785357953028025:ℝ)*(r-(79/200:ℝ))^0*((637/1200:ℝ)-r)^8 + (2022092731453728987242496/12457785357953028025:ℝ)*(r-(79/200:ℝ))^1*((637/1200:ℝ)-r)^7 + (10641317401425423011309568/12457785357953028025:ℝ)*(r-(79/200:ℝ))^2*((637/1200:ℝ)-r)^6 + (24639517032378527009875968/12457785357953028025:ℝ)*(r-(79/200:ℝ))^3*((637/1200:ℝ)-r)^5 + (6174657923095921459389696/2491557071590605605:ℝ)*(r-(79/200:ℝ))^4*((637/1200:ℝ)-r)^4 + (22098785106243529719470592/12457785357953028025:ℝ)*(r-(79/200:ℝ))^5*((637/1200:ℝ)-r)^3 + (8843151939179947854507648/12457785357953028025:ℝ)*(r-(79/200:ℝ))^6*((637/1200:ℝ)-r)^2 + (1795249145491503220347264/12457785357953028025:ℝ)*(r-(79/200:ℝ))^7*((637/1200:ℝ)-r)^1 + (145872797130502554458904/12457785357953028025:ℝ)*(r-(79/200:ℝ))^8*((637/1200:ℝ)-r)^0 := by unfold quartic; ring
  have hp : 0≤r-(8/3:ℝ)*quartic r*(1-quartic r)-(1/10000000:ℝ) := by rw [he]; positivity
  linarith only [hp]

lemma quartic_cap_poly_1 {r:ℝ} (hr:r∈Icc (637/1200:ℝ) (479/800:ℝ)) :
    (8/3:ℝ)*quartic r*(1-quartic r)≤r := by
  have hl : 0≤r-(637/1200:ℝ) := sub_nonneg.mpr hr.1
  have hu : 0≤(479/800:ℝ)-r := sub_nonneg.mpr hr.2
  have he : r-(8/3:ℝ)*quartic r*(1-quartic r)-(1/10000000:ℝ) =
    (37343436065408653941479424/12457785357953028025:ℝ)*(r-(637/1200:ℝ))^0*((479/800:ℝ)-r)^8 + (218329342161991435093303296/12457785357953028025:ℝ)*(r-(637/1200:ℝ))^1*((479/800:ℝ)-r)^7 + (505783344687681532854970368/12457785357953028025:ℝ)*(r-(637/1200:ℝ))^2*((479/800:ℝ)-r)^6 + (586736977997481131452704768/12457785357953028025:ℝ)*(r-(637/1200:ℝ))^3*((479/800:ℝ)-r)^5 + (76177094565115399735178496/2491557071590605605:ℝ)*(r-(637/1200:ℝ))^4*((479/800:ℝ)-r)^4 + (222056334656784469020436992/12457785357953028025:ℝ)*(r-(637/1200:ℝ))^5*((479/800:ℝ)-r)^3 + (200800305393913204441746048/12457785357953028025:ℝ)*(r-(637/1200:ℝ))^6*((479/800:ℝ)-r)^2 + (130431517445084725503713664/12457785357953028025:ℝ)*(r-(637/1200:ℝ))^7*((479/800:ℝ)-r)^1 + (32741625248235314790977304/12457785357953028025:ℝ)*(r-(637/1200:ℝ))^8*((479/800:ℝ)-r)^0 := by unfold quartic; ring
  have hp : 0≤r-(8/3:ℝ)*quartic r*(1-quartic r)-(1/10000000:ℝ) := by rw [he]; positivity
  linarith only [hp]

lemma quartic_cap_poly_2 {r:ℝ} (hr:r∈Icc (479/800:ℝ) (2/3:ℝ)) :
    (8/3:ℝ)*quartic r*(1-quartic r)≤r := by
  have hl : 0≤r-(479/800:ℝ) := sub_nonneg.mpr hr.1
  have hu : 0≤(2/3:ℝ)-r := sub_nonneg.mpr hr.2
  have he : r-(8/3:ℝ)*quartic r*(1-quartic r)-(1/10000000:ℝ) =
    (32741625248235314790977304/12457785357953028025:ℝ)*(r-(479/800:ℝ))^0*((2/3:ℝ)-r)^8 + (15737379461067212446076928/498311414318121121:ℝ)*(r-(479/800:ℝ))^1*((2/3:ℝ)-r)^7 + (81672843558603292159168512/498311414318121121:ℝ)*(r-(479/800:ℝ))^2*((2/3:ℝ)-r)^6 + (235981919035699122733056000/498311414318121121:ℝ)*(r-(479/800:ℝ))^3*((2/3:ℝ)-r)^5 + (414325433731694159993241600/498311414318121121:ℝ)*(r-(479/800:ℝ))^4*((2/3:ℝ)-r)^4 + (453499398278084265246720000/498311414318121121:ℝ)*(r-(479/800:ℝ))^5*((2/3:ℝ)-r)^3 + (303087682730152112947200000/498311414318121121:ℝ)*(r-(479/800:ℝ))^6*((2/3:ℝ)-r)^2 + (113422069316840325120000000/498311414318121121:ℝ)*(r-(479/800:ℝ))^7*((2/3:ℝ)-r)^1 + (18245141539690905600000000/498311414318121121:ℝ)*(r-(479/800:ℝ))^8*((2/3:ℝ)-r)^0 := by unfold quartic; ring
  have hp : 0≤r-(8/3:ℝ)*quartic r*(1-quartic r)-(1/10000000:ℝ) := by rw [he]; positivity
  linarith only [hp]

lemma quartic_from_cap {r P:ℝ} (hr:r∈Icc (79/200:ℝ) (2/3:ℝ)) (hP:P≤1/2)
    (hcap:r≤(8/3:ℝ)*P*(1-P)) : quartic r≤P := by
  have hr0 : 0≤r := by linarith only [hr.1]
  have h2 : r^2≤(2/3:ℝ)^2 := (sq_le_sq₀ hr0 (by norm_num)).mpr hr.2
  have h4 : r^4≤(2/3:ℝ)^4 := pow_le_pow_left₀ hr0 hr.2 4
  apply cap_envelope hP (by unfold quartic; nlinarith only [h2,h4]) hcap

  by_cases h0 : r≤(637/1200:ℝ)
  · exact quartic_cap_poly_0 ⟨by linarith only [hr.1],h0⟩
  by_cases h1 : r≤(479/800:ℝ)
  · exact quartic_cap_poly_1 ⟨by linarith only [h0],h1⟩
  exact quartic_cap_poly_2 ⟨by linarith only [h1],hr.2⟩

lemma large_cap_poly_0 {r:ℝ} (hr:r∈Icc (21/40:ℝ) (2/3:ℝ)) :
    (8/3:ℝ)*large r*(1-large r)≤r := by
  have hl : 0≤r-(21/40:ℝ) := sub_nonneg.mpr hr.1
  have hu : 0≤(2/3:ℝ)-r := sub_nonneg.mpr hr.2
  have he : r-(8/3:ℝ)*large r*(1-large r)-(1/10000000:ℝ) =
    (22643631/20880250:ℝ)*(r-(21/40:ℝ))^0*((2/3:ℝ)-r)^4 + (631811232/10440125:ℝ)*(r-(21/40:ℝ))^1*((2/3:ℝ)-r)^3 + (2057374848/10440125:ℝ)*(r-(21/40:ℝ))^2*((2/3:ℝ)-r)^2 + (2438965632/10440125:ℝ)*(r-(21/40:ℝ))^3*((2/3:ℝ)-r)^1 + (3041528224/31320375:ℝ)*(r-(21/40:ℝ))^4*((2/3:ℝ)-r)^0 := by unfold large; ring
  have hp : 0≤r-(8/3:ℝ)*large r*(1-large r)-(1/10000000:ℝ) := by rw [he]; positivity
  linarith only [hp]

lemma large_from_cap {r P:ℝ} (hr:r∈Icc (21/40:ℝ) (2/3:ℝ)) (hP:P≤1/2)
    (hcap:r≤(8/3:ℝ)*P*(1-P)) : large r≤P := by
  have hr0 : 0≤r := by linarith only [hr.1]
  have h2 : r^2≤(2/3:ℝ)^2 := (sq_le_sq₀ hr0 (by norm_num)).mpr hr.2
  have h4 : r^4≤(2/3:ℝ)^4 := pow_le_pow_left₀ hr0 hr.2 4
  apply cap_envelope hP (by unfold large; nlinarith only [h2,h4]) hcap

  exact large_cap_poly_0 ⟨by linarith only [hr.1],hr.2⟩

end GaussianPropeller.FourCertificates

end OAI
end CapCertificatesSec

-- ===== FourAlgebra =====
section FourAlgebraSec

namespace OAI

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open Metric
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace GaussianPropeller.FourAlgebra
open scoped RealInnerProductSpace

lemma quartic_positive {t L c₀ c₁ c₂ c₄:ℝ} (ht:0≤t) (htL:t≤L) (hL:0<L)
    (hc₄:0≤c₄) (hconc:c₂+3*c₄*L^2≤0) (hc₀:0<c₀)
    (hend:0<c₀+c₁*L+c₂*L^2+c₄*L^4) : 0<c₀+c₁*t+c₂*t^2+c₄*t^4 := by
  have ht2 : t^2≤L^2 := (sq_le_sq₀ ht hL.le).mpr htL
  have htL' : L*t≤L^2 := by nlinarith only [mul_le_mul_of_nonneg_left htL hL.le]
  have hb : 0≤-c₂-c₄*(t^2+L*t+L^2) := by
    have hh := mul_le_mul_of_nonneg_left (show t^2+L*t+L^2≤3*L^2 by linarith only [ht2,htL']) hc₄
    linarith only [hh,hconc]
  have hp:=mul_nonneg (mul_nonneg ht (sub_nonneg.mpr htL)) hb
  have hid : L*(c₀+c₁*t+c₂*t^2+c₄*t^4) =
      (L-t)*c₀+t*(c₀+c₁*L+c₂*L^2+c₄*L^4)+L*(t*(L-t)*(-c₂-c₄*(t^2+L*t+L^2))) := by ring
  have hlin : 0<(L-t)*c₀+t*(c₀+c₁*L+c₂*L^2+c₄*L^4) := by
    by_cases htz:t=0
    · subst t; simpa using mul_pos hL hc₀
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr htL) hc₀.le)
        (mul_pos (lt_of_le_of_ne ht (Ne.symm htz)) hend)
  have hm:=mul_nonneg hL.le hp
  nlinarith only [hid,hlin,hm,hL]

lemma small_numeric_one {t:ℝ} (ht:t∈Set.Icc (0:ℝ) (39/250:ℝ)) :
    4*(150/157:ℝ)^2*t^2*(13/10:ℝ)^4 <
      (1-2*t^2)^2-(10/3:ℝ)*((10003/40000:ℝ)-(83/200:ℝ)*t+(81/250:ℝ)*t^2) := by
  have hh:=quartic_positive (c₀:=(1997/12000:ℝ)) (c₁:=(83/60:ℝ))
    (c₂:=-(9556648/616225:ℝ)) (c₄:=4) ht.1 ht.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  nlinarith only [hh]

lemma small_numeric_two {t:ℝ} (ht:t∈Set.Icc (0:ℝ) (39/250:ℝ)) :
    4*(150/157:ℝ)^2*t^2*(4/3:ℝ)^4 <
      (1-(14/9:ℝ)*t^2)^2-(10/3:ℝ)*((10003/40000:ℝ)-(83/200:ℝ)*t+(81/250:ℝ)*t^2) := by
  have hh:=quartic_positive (c₀:=(1997/12000:ℝ)) (c₁:=(83/60:ℝ))
    (c₂:=-(87244007/5546025:ℝ)) (c₄:=(196/81:ℝ)) ht.1 ht.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  nlinarith only [hh]

lemma pair_product {a b B:ℝ} (ha:0≤a) (hb:0≤b) (hab:a+b≤B) :
    (1+a)^2*(1+b)^2≤(1+B/2)^4 := by
  have hB:0≤B := (add_nonneg ha hb).trans hab
  have hh : (1+a)*(1+b)≤(1+B/2)^2 := by
    have hs:(a+b)^2≤B^2 := (sq_le_sq₀ (add_nonneg ha hb) hB).mpr hab
    nlinarith only [hs,hab,sq_nonneg (a-b)]
  have hq:((1+a)*(1+b))^2≤((1+B/2)^2)^2 :=
    (sq_le_sq₀ (by positivity) (sq_nonneg _)).mpr hh
  nlinarith only [hq]

lemma small_core {t a b c H V D:ℝ} (ht:t∈Set.Icc (0:ℝ) (39/250:ℝ))
    (ha:0≤a) (hb:0≤b) (hc:0≤c) (hs:a+b+c=1) (hac:a≤c) (hbc:b≤c)
    (hH:H=1-t^2-(a^2+b^2+c^2)*t^2)
    (hV:(3/5:ℝ)*V≤(10003/40000:ℝ)-(83/200:ℝ)*t+(81/250:ℝ)*t^2)
    (hD:4*D=H^2-2*V)
    (hpair:D≤(3/Real.pi)^2*t^2*(1+a)^2*(1+b)^2) : False := by
  have hk : (3/Real.pi)^2≤(150/157:ℝ)^2 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num)).mpr
    rw [div_le_iff₀ Real.pi_pos]
    have hp:=Real.pi_gt_d2
    linarith only [hp]
  have hab : a+b≤2/3 := by linarith only [hac,hbc,hs]
  have ht2 : t^2≤(39/250:ℝ)^2 := (sq_le_sq₀ ht.1 (by norm_num)).mpr ht.2
  have hcoef : a^2+b^2+c^2≤1 := by
    nlinarith only [hs,mul_nonneg ha hb,mul_nonneg ha hc,mul_nonneg hb hc]
  have hpair' : D≤(150/157:ℝ)^2*t^2*(1+a)^2*(1+b)^2 := hpair.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk (sq_nonneg t)) (sq_nonneg (1+a))) (sq_nonneg (1+b)))
  by_cases hsmall : a+b≤3/5
  · have hprod := pair_product ha hb hsmall
    have hd : D≤(150/157:ℝ)^2*t^2*(13/10:ℝ)^4 := by
      have hh:=mul_le_mul_of_nonneg_left hprod (mul_nonneg (sq_nonneg (150/157:ℝ)) (sq_nonneg t))
      norm_num at hh
      nlinarith only [hpair',hh]
    have hl : 1-2*t^2≤H := by
      have hh:=mul_le_mul_of_nonneg_right hcoef (sq_nonneg t)
      nlinarith only [hh,hH]
    have hl0 : 0≤1-2*t^2 := by nlinarith only [ht2]
    have hsq : (1-2*t^2)^2≤H^2 := (sq_le_sq₀ hl0 (hl0.trans hl)).mpr hl
    have hn:=small_numeric_one ht
    nlinarith only [hV,hD,hd,hsq,hn]
  · have hablo : 3/5≤a+b := (lt_of_not_ge hsmall).le
    have hcoef' : a^2+b^2+c^2≤5/9 := by
      have hh:=mul_nonneg (sub_nonneg.mpr hab) (show 0≤2*(a+b)-2/3 by linarith only [hablo])
      nlinarith only [hs,hh,mul_nonneg ha hb]
    have hprod := pair_product ha hb hab
    have hd : D≤(150/157:ℝ)^2*t^2*(4/3:ℝ)^4 := by
      have hh:=mul_le_mul_of_nonneg_left hprod (mul_nonneg (sq_nonneg (150/157:ℝ)) (sq_nonneg t))
      norm_num at hh
      nlinarith only [hpair',hh]
    have hl : 1-(14/9:ℝ)*t^2≤H := by
      have hh:=mul_le_mul_of_nonneg_right hcoef' (sq_nonneg t)
      nlinarith only [hh,hH]
    have hl0 : 0≤1-(14/9:ℝ)*t^2 := by nlinarith only [ht2]
    have hsq : (1-(14/9:ℝ)*t^2)^2≤H^2 := (sq_le_sq₀ hl0 (hl0.trans hl)).mpr hl
    have hn:=small_numeric_two ht
    nlinarith only [hV,hD,hd,hsq,hn]

lemma small_exclusion {t a b c H V D:ℝ} (ht:t∈Set.Icc (0:ℝ) (39/250:ℝ))
    (ha:0≤a) (hb:0≤b) (hc:0≤c) (hs:a+b+c=1)
    (hH:H=1-t^2-(a^2+b^2+c^2)*t^2)
    (hV:(3/5:ℝ)*V≤(10003/40000:ℝ)-(83/200:ℝ)*t+(81/250:ℝ)*t^2)
    (hD:4*D=H^2-2*V)
    (hab:D≤(3/Real.pi)^2*t^2*(1+a)^2*(1+b)^2)
    (hac:D≤(3/Real.pi)^2*t^2*(1+a)^2*(1+c)^2)
    (hbc:D≤(3/Real.pi)^2*t^2*(1+b)^2*(1+c)^2) : False := by
  by_cases hac':a≤c
  · by_cases hbc':b≤c
    · exact small_core ht ha hb hc hs hac' hbc' hH hV hD hab
    · apply small_core (a:=a) (b:=c) (c:=b) ht ha hc hb (by linarith only [hs])
        (hac'.trans (le_of_not_ge hbc')) (le_of_not_ge hbc')
        (by nlinarith only [hH]) hV hD hac
  · by_cases hba:b≤a
    · exact small_core (a:=b) (b:=c) (c:=a) ht hb hc ha (by linarith only [hs]) hba
        (le_of_not_ge hac') (by nlinarith only [hH]) hV hD hbc
    · exact small_core (a:=a) (b:=c) (c:=b) ht ha hc hb (by linarith only [hs])
        (le_of_not_ge hba) ((le_of_not_ge hac').trans (le_of_not_ge hba))
        (by nlinarith only [hH]) hV hD hac

end GaussianPropeller.FourAlgebra

end OAI
end FourAlgebraSec

-- ===== Scalar =====
section ScalarSec

namespace OAI

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open Metric
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace GaussianPropeller
namespace Scalar

def charge (A u : ℝ) : ℝ := 0.415 * u - (A - 0.15) * u ^ 2

theorem third_radius_gt {L u : ℝ} (hu : 0 < u) (hL : L ≤ 8 / 9)
    (hcharge : (1 - L) * (0.415 / u - 0.734) ≤ 0.116) : 0.23 < u := by
  by_contra! h
  have hd : (0.415 : ℝ) / 0.23 ≤ 0.415 / u :=
    div_le_div_of_nonneg_left (by norm_num) hu h
  have hm := mul_le_mul_of_nonneg_left (sub_le_sub_right hd 0.734)
    (show 0 ≤ 1 - L by linarith)
  norm_num at hm
  nlinarith

theorem small_minimum_interval {L u t a b M : ℝ}
    (ht : 0 ≤ t) (htq : t ≤ 0.066) (hL : L ≤ 8 / 9)
    (hua : a ≤ u) (hub : u ≤ b) (ha : 0.066 < a)
    (hden : 0 < 0.415 / b - 0.734) (hM : 0 ≤ M)
    (hrow : (0.116 : ℝ) ≤
      (1 - (b ^ 2 + 2 * (0.066 : ℝ) ^ 2 + M)) * (0.415 / b - 0.734))
    (hmargin : 8 * (0.066 : ℝ) ^ 2 < (a ^ 2 - (0.066 : ℝ) ^ 2) * M)
    (hcharge : (1 - L) * (0.415 / u - 0.734) ≤ 0.116)
    (hdet : (u ^ 2 - t ^ 2) * (L - u ^ 2 - 2 * t ^ 2) ≤ 8 * t ^ 2) : False := by
  have hup : 0 < u := by linarith
  have hb : 0 < b := lt_of_lt_of_le hup hub
  have hd := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 0.415 by norm_num) hup hub
  have hm := mul_le_mul_of_nonneg_left (sub_le_sub_right hd 0.734)
    (show 0 ≤ 1 - L by linarith)
  have hLc : b ^ 2 + 2 * (0.066 : ℝ) ^ 2 + M ≤ L := by
    have hh := le_of_mul_le_mul_right ((hm.trans hcharge).trans hrow) hden
    linarith
  have hub2 : u ^ 2 ≤ b ^ 2 := by nlinarith
  have hua2 : a ^ 2 ≤ u ^ 2 := by nlinarith
  have ht2 : t ^ 2 ≤ (0.066 : ℝ) ^ 2 := by nlinarith
  have hfirst : a ^ 2 - (0.066 : ℝ) ^ 2 ≤ u ^ 2 - t ^ 2 := by linarith
  have hfirst0 : 0 ≤ u ^ 2 - t ^ 2 := by nlinarith
  have hsecond : M ≤ L - u ^ 2 - 2 * t ^ 2 := by linarith
  have hp := mul_le_mul hfirst hsecond hM hfirst0
  nlinarith

theorem minimum_gt {L u t : ℝ} (ht : 0 ≤ t) (hu : 0.23 < u)
    (hL : L ≤ 8 / 9) (hL2 : 2 * u ^ 2 ≤ L)
    (hcharge : (1 - L) * (0.415 / u - 0.734) ≤ 0.116)
    (hdet : (u ^ 2 - t ^ 2) * (L - u ^ 2 - 2 * t ^ 2) ≤ 8 * t ^ 2) :
    0.066 < t := by
  by_contra! htq
  by_cases hbig : 0.44 ≤ u
  · have ht2 : t ^ 2 ≤ (0.066 : ℝ) ^ 2 := by nlinarith
    have hu2 : (0.44 : ℝ) ^ 2 ≤ u ^ 2 := by nlinarith
    have hfirst : (0.44 : ℝ) ^ 2 - (0.066 : ℝ) ^ 2 ≤ u ^ 2 - t ^ 2 := by linarith
    have hsecond : (0.44 : ℝ) ^ 2 - 2 * (0.066 : ℝ) ^ 2 ≤
        L - u ^ 2 - 2 * t ^ 2 := by linarith
    have hp := mul_le_mul hfirst hsecond (by norm_num)
      (show 0 ≤ u ^ 2 - t ^ 2 by nlinarith)
    norm_num at hp
    nlinarith
  · have hb : u ≤ 0.44 := le_of_lt (lt_of_not_ge hbig)
    by_cases h30 : u ≤ 0.30
    · exact small_minimum_interval (a := 0.23) (b := 0.30) (M := 0.72264)
        ht htq hL hu.le h30 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hcharge hdet
    by_cases h35 : u ≤ 0.35
    · exact small_minimum_interval (a := 0.30) (b := 0.35) (M := 0.61198)
        ht htq hL (by linarith) h35 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hcharge hdet
    by_cases h41 : u ≤ 0.41
    · exact small_minimum_interval (a := 0.35) (b := 0.41) (M := 0.40621)
        ht htq hL (by linarith) h41 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hcharge hdet
    · exact small_minimum_interval (a := 0.41) (b := 0.44) (M := 0.24314)
        ht htq hL (by linarith) hb (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hcharge hdet

theorem first_constraint_rational {L c t : ℝ}
    (h : (c - t ^ 2) * (L - c - 2 * t ^ 2) ≤ 8 * (3 / Real.pi) ^ 2 * t ^ 2) :
    (c - t ^ 2) * (L - c - 2 * t ^ 2) ≤ 8 * t ^ 2 := by
  have hratio : (3 : ℝ) / Real.pi ≤ 1 :=
    (div_le_one Real.pi_pos).mpr Real.pi_gt_three.le
  have hratio0 : (0 : ℝ) ≤ 3 / Real.pi := by positivity
  have hsq : ((3 : ℝ) / Real.pi) ^ 2 ≤ 1 := by nlinarith
  have hh := mul_le_mul_of_nonneg_right hsq (sq_nonneg t)
  nlinarith

theorem final_contradiction {c t : ℝ} (ht : 0 < t) (ht12 : t < 0.12)
    (hc : 2.6 * t < c)
    (hdet : (3 / 2 : ℝ) * (c - t ^ 2) ^ 2 ≤ 10 * (3 / Real.pi) ^ 2 * t ^ 2) :
    False := by
  have hp : 0 < Real.pi := Real.pi_pos
  have hratio : (3 : ℝ) / Real.pi < 150 / 157 := by
    rw [div_lt_iff₀ hp]
    nlinarith [Real.pi_gt_d2]
  have hratio0 : (0 : ℝ) ≤ 3 / Real.pi := by positivity
  have hratio2 : ((3 : ℝ) / Real.pi) ^ 2 < (150 / 157 : ℝ) ^ 2 := by nlinarith
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have htop := mul_lt_mul_of_pos_right hratio2 ht2
  have hc' : (2.48 : ℝ) * t < c - t ^ 2 := by nlinarith
  have hcsq : ((2.48 : ℝ) * t) ^ 2 < (c - t ^ 2) ^ 2 := by nlinarith
  nlinarith

theorem charge_concave {A : ℝ} (hA : 0.15 ≤ A) :
    ConcaveOn ℝ Set.univ (charge A) := by
  have hlin : ConcaveOn ℝ (Set.univ : Set ℝ) (fun u : ℝ => (0.415 : ℝ) * u) :=
    (concaveOn_id convex_univ).smul (by norm_num)
  have hquad : ConvexOn ℝ (Set.univ : Set ℝ) (fun u : ℝ => (A - 0.15) * u ^ 2) :=
    (Even.convexOn_pow (by decide : Even (2 : ℕ))).smul (by linarith)
  exact hlin.sub hquad

theorem min_charge_le {A a b u : ℝ} (hA : 0.15 ≤ A)
    (ha : a ≤ u) (hb : u ≤ b) : min (charge A a) (charge A b) ≤ charge A u :=
  (charge_concave hA).min_le_of_mem_Icc (Set.mem_univ _) (Set.mem_univ _) ⟨ha, hb⟩

noncomputable def finalBudget (A k t : ℝ) : ℝ :=
  charge A (Real.sqrt (2.6 * t)) + k * charge A t

theorem finalBudget_concave {A k : ℝ} (hA : 0.15 ≤ A) (hk : 0 ≤ k) :
    ConcaveOn ℝ (Set.Ici 0) (finalBudget A k) := by
  have hsqrt : ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ =>
      (0.415 * Real.sqrt 2.6) * Real.sqrt t) :=
    Real.strictConcaveOn_sqrt.concaveOn.smul (by positivity)
  have hlin : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ => (2.6 * (A - 0.15)) * t) :=
    (convexOn_id (convex_Ici (0 : ℝ))).smul (by positivity)
  have hquad := ((charge_concave hA).subset (Set.subset_univ _) (convex_Ici 0)).smul hk
  have heq : Set.EqOn
      (fun t : ℝ => (0.415 * Real.sqrt 2.6) * Real.sqrt t -
        (2.6 * (A - 0.15)) * t + k * charge A t)
      (finalBudget A k) (Set.Ici 0) := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have hsq := Real.sq_sqrt (show 0 ≤ 2.6 * t by positivity)
    dsimp [finalBudget, charge]
    rw [hsq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2.6)]
    ring
  exact ((hsqrt.sub hlin).add hquad).congr heq

theorem clipped_charge {A s q u δ : ℝ} (hd : 0 < A - 0.15) (hs : 0 < s)
    (hq : 0 ≤ q) (hqu : q ≤ u) (hds : (A - 0.15) * s = 0.415)
    (hδ0 : 0 ≤ δ) (hδ : charge A u ≤ δ) :
    (A - 0.15) * q / (s + q) * (s ^ 2 - u ^ 2) ≤ δ := by
  have hden : 0 < s + q := by positivity
  have hcoef : 0 ≤ (A - 0.15) * q / (s + q) := by positivity
  by_cases hu : s ≤ u
  · have hsq : s ^ 2 - u ^ 2 ≤ 0 := by nlinarith
    exact (mul_nonpos_of_nonneg_of_nonpos hcoef hsq).trans hδ0
  · have hu' : u ≤ s := le_of_lt (lt_of_not_ge hu)
    have hprod : 0 ≤ (A - 0.15) * s * ((s - u) * (u - q)) :=
      mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hqu))
    have hdiff : 0 ≤ charge A u -
        (A - 0.15) * q / (s + q) * (s ^ 2 - u ^ 2) := by
      have heq : (charge A u - (A - 0.15) * q / (s + q) * (s ^ 2 - u ^ 2)) *
          (s + q) = (A - 0.15) * s * ((s - u) * (u - q)) := by
        dsimp [charge]
        rw [← hds]
        field_simp
        ring
      exact nonneg_of_mul_nonneg_left (heq.symm ▸ hprod) hden
    linarith

noncomputable def smallRoot (A k : ℝ) : ℝ :=
  (0.415 - Real.sqrt (0.415 ^ 2 - 4 * (A - 0.15) * (1 - A) / k)) /
    (2 * (A - 0.15))

noncomputable def threshold (A : ℝ) : ℝ := 0.415 / (A - 0.15)

noncomputable def clipCoeff (A : ℝ) : ℝ := (A - 0.15) * 0.42 / (threshold A + 0.42)

theorem smallRoot_five :
    0.066 < smallRoot 0.929 2 ∧ smallRoot 0.929 2 < 0.109 ∧
    2 * charge 0.929 (smallRoot 0.929 2) = 1 - 0.929 := by
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 61607 / 1000000)
  have hnn := Real.sqrt_nonneg (61607 / 1000000 : ℝ)
  norm_num only [smallRoot, charge] at *
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

theorem smallRoot_six :
    0.066 < smallRoot 0.884 3 ∧ smallRoot 0.884 3 < 0.12 ∧
    3 * charge 0.884 (smallRoot 0.884 3) = 1 - 0.884 := by
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 176099 / 3000000)
  have hnn := Real.sqrt_nonneg (176099 / 3000000 : ℝ)
  norm_num only [smallRoot, charge] at *
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

structure Regime (A : ℝ) (k : ℕ) : Prop where
  A_lower : 0.884 ≤ A
  A_upper : A < 1
  k_lower : 2 ≤ k
  root_lower : 0.066 < smallRoot A k
  root_upper : smallRoot A k < 0.12
  root_eq : (k : ℝ) * charge A (smallRoot A k) = 1 - A
  root_cap : 2.6 * smallRoot A k < (threshold A) ^ 2
  root_slope : (A - 0.15) * (0.42 + smallRoot A k) < 0.415
  cap_charge : 1 - A < (k : ℝ) * charge A 0.42
  tail_end_charge : charge A 0.066 ≤ charge A 0.45
  base_charge_pos : 0 < charge A 0.066
  four_margin : 1 - A < clipCoeff A *
      (4 * (threshold A) ^ 2 - 1 + ((k : ℝ) - 1) * 0.066 ^ 2) +
      ((k : ℝ) - 1) * charge A 0.066
  third_margin : 1 - A < charge A 0.23 + (k : ℝ) * charge A 0.066
  final_margin : 1 - A < finalBudget A k 0.066

theorem regime_five : Regime 0.929 2 := by
  obtain ⟨hl, hu, he⟩ := smallRoot_five
  have hsqrt := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 429)
  have hsqrt0 := Real.sqrt_nonneg (429 : ℝ)
  constructor
  · norm_num
  · norm_num
  · norm_num
  · exact hl
  · simpa using hu.trans (by norm_num : (0.109 : ℝ) < 0.12)
  · exact he
  · norm_num [threshold]; nlinarith
  · norm_num; nlinarith
  · norm_num [charge]
  · norm_num [charge]
  · norm_num [charge]
  · norm_num [clipCoeff, threshold, charge]
  · norm_num [charge]
  · norm_num [finalBudget, charge]
    nlinarith

theorem regime_six : Regime 0.884 3 := by
  obtain ⟨hl, hu, he⟩ := smallRoot_six
  have hsqrt := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 429)
  have hsqrt0 := Real.sqrt_nonneg (429 : ℝ)
  constructor
  · norm_num
  · norm_num
  · norm_num
  · exact hl
  · exact hu
  · exact he
  · norm_num [threshold]; nlinarith
  · norm_num; nlinarith
  · norm_num [charge]
  · norm_num [charge]
  · norm_num [charge]
  · norm_num [clipCoeff, threshold, charge]
  · norm_num [charge]
  · norm_num [finalBudget, charge]
    nlinarith

structure RadiusData (m : ℕ) (A : ℝ) where
  r : ℕ → ℝ
  δ : ℕ → ℝ
  pos : ∀ i < m, 0 < r i
  ordered : AntitoneOn r (Set.Iio m)
  cap : ∀ i < m, r i ≤ 2 / 3
  norm : ∑ i ∈ Finset.range m, r i ^ 2 = 1
  nonneg : ∀ i < m, 0 ≤ δ i
  lower : ∀ i < m, charge A (r i) ≤ δ i
  budget : ∑ i ∈ Finset.range m, δ i = 1 - A

theorem sum_split (f : ℕ → ℝ) {p m : ℕ} (hp : p ≤ m) :
    (∑ i ∈ Finset.range p, f i) + (∑ i ∈ Finset.range (m - p), f (p + i)) =
      ∑ i ∈ Finset.range m, f i := by
  rw [← Finset.sum_range_add, Nat.add_sub_of_le hp]

theorem sum_prefix_le (f : ℕ → ℝ) {p m : ℕ} (hp : p ≤ m)
    (hf : ∀ i < m, 0 ≤ f i) :
    (∑ i ∈ Finset.range p, f i) ≤ ∑ i ∈ Finset.range m, f i := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hp)
    (fun i hi _ => hf i (Finset.mem_range.mp hi))

namespace RadiusData

variable {m : ℕ} {A : ℝ} (D : RadiusData m A)

theorem radius_le {i j : ℕ} (hj : j < m) (hij : i ≤ j) : D.r j ≤ D.r i :=
  D.ordered (show i ∈ Set.Iio m by exact lt_of_le_of_lt hij hj) hj hij

theorem minimum_le {i : ℕ} (hi : i < m) : D.r (m - 1) ≤ D.r i :=
  D.radius_le (by omega) (by omega)

theorem prefix_norm {p : ℕ} (hp : p ≤ m) :
    (∑ i ∈ Finset.range p, D.r i ^ 2) ≤ 1 := by
  simpa [D.norm] using sum_prefix_le (fun i => D.r i ^ 2) hp (fun i _ => sq_nonneg _)

theorem prefix_budget {p : ℕ} (hp : p ≤ m) :
    (∑ i ∈ Finset.range p, D.δ i) ≤ 1 - A := by
  simpa [D.budget] using sum_prefix_le D.δ hp D.nonneg

theorem first_two_cap (hm : 2 ≤ m) : D.r 0 ^ 2 + D.r 1 ^ 2 ≤ 8 / 9 := by
  have h0 := D.cap 0 (by omega)
  have h1 := D.cap 1 (by omega)
  have hp0 := D.pos 0 (by omega)
  have hp1 := D.pos 1 (by omega)
  nlinarith

theorem third_twice (hm : 3 ≤ m) : 2 * D.r 2 ^ 2 ≤ D.r 0 ^ 2 + D.r 1 ^ 2 := by
  have hp := D.pos 2 (by omega)
  have h0 := D.radius_le (by omega : 2 < m) (by omega : 0 ≤ 2)
  have h1 := D.radius_le (by omega : 2 < m) (by omega : 1 ≤ 2)
  nlinarith

theorem common_charge (hm : 3 ≤ m) (hA : 0.884 ≤ A) :
    (1 - (D.r 0 ^ 2 + D.r 1 ^ 2)) * (0.415 / D.r 2 - 0.734) ≤ 0.116 := by
  let u := D.r 2
  have hu : 0 < u := D.pos 2 (by omega)
  have hterm : ∀ i < m - 2,
      D.r (2 + i) ^ 2 * (0.415 / u - (A - 0.15)) ≤ D.δ (2 + i) := by
    intro i hi
    have hi' : 2 + i < m := by omega
    have hri := D.pos (2 + i) hi'
    have hle : D.r (2 + i) ≤ u := D.radius_le hi' (by omega)
    have hmul : D.r (2 + i) ^ 2 * (0.415 / u) ≤ 0.415 * D.r (2 + i) := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hu).mpr
      nlinarith [mul_nonneg (le_of_lt hri) (sub_nonneg.mpr hle)]
    have hlower := D.lower (2 + i) hi'
    dsimp [charge] at hlower
    nlinarith
  have hsum := Finset.sum_le_sum (fun i hi => hterm i (Finset.mem_range.mp hi))
  rw [← Finset.sum_mul] at hsum
  have hn := sum_split (fun i => D.r i ^ 2) (by omega : 2 ≤ m)
  have hb := sum_split D.δ (by omega : 2 ≤ m)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hn hb
  rw [D.norm] at hn
  rw [D.budget] at hb
  have hd0 := D.nonneg 0 (by omega)
  have hd1 := D.nonneg 1 (by omega)
  have hL : 0 ≤ D.r 0 ^ 2 + D.r 1 ^ 2 := by positivity
  have hAdj : 0 ≤ (A - 0.884) * (D.r 0 ^ 2 + D.r 1 ^ 2) := by positivity
  have hns : (∑ i ∈ Finset.range (m - 2), D.r (2 + i) ^ 2) =
      1 - (D.r 0 ^ 2 + D.r 1 ^ 2) := by linarith
  rw [hns] at hsum
  dsimp [u] at hsum
  nlinarith

theorem tail_coarse_cap (hm : 5 ≤ m) {i : ℕ} (hi : i < m) (hi4 : 4 ≤ i) :
    D.r i ≤ 0.45 := by
  have hn := D.prefix_norm (by omega : 5 ≤ m)
  have hp := D.pos i hi
  have h0 := D.radius_le hi (by omega : 0 ≤ i)
  have h1 := D.radius_le hi (by omega : 1 ≤ i)
  have h2 := D.radius_le hi (by omega : 2 ≤ i)
  have h3 := D.radius_le hi (by omega : 3 ≤ i)
  have h4 := D.radius_le hi hi4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hn
  nlinarith

theorem block_budget {p q : ℕ} (hpq : p + q ≤ m) :
    ∑ i ∈ Finset.range q, D.δ (p + i) ≤ 1 - A := by
  have h := D.prefix_budget hpq
  have hs := sum_split D.δ (by omega : p ≤ p + q)
  rw [Nat.add_sub_cancel_left] at hs
  have hn : 0 ≤ ∑ i ∈ Finset.range p, D.δ i :=
    Finset.sum_nonneg (fun i hi => D.nonneg i (by have := Finset.mem_range.mp hi; omega))
  linarith

theorem prefix_block_budget {p q : ℕ} (hpq : p + q ≤ m) :
    (∑ i ∈ Finset.range p, D.δ i) +
      (∑ i ∈ Finset.range q, D.δ (p + i)) ≤ 1 - A := by
  rw [← Finset.sum_range_add]
  exact D.prefix_budget hpq

theorem prefix_block_norm {p q : ℕ} (hpq : p + q ≤ m) :
    (∑ i ∈ Finset.range p, D.r i ^ 2) +
      (∑ i ∈ Finset.range q, D.r (p + i) ^ 2) ≤ 1 := by
  rw [← Finset.sum_range_add]
  exact D.prefix_norm hpq

theorem minimum_lower (hm : 5 ≤ m) (hA : 0.884 ≤ A)
    (hdet : (D.r 2 ^ 2 - D.r (m - 1) ^ 2) *
      (D.r 0 ^ 2 + D.r 1 ^ 2 - D.r 2 ^ 2 - 2 * D.r (m - 1) ^ 2) ≤
        8 * (3 / Real.pi) ^ 2 * D.r (m - 1) ^ 2) :
    0.066 < D.r (m - 1) := by
  have hc := D.common_charge (by omega) hA
  have hL := D.first_two_cap (by omega)
  have hu := third_radius_gt (D.pos 2 (by omega)) hL hc
  exact minimum_gt (D.pos (m - 1) (by omega)).le hu hL
    (D.third_twice (by omega)) hc (first_constraint_rational hdet)

theorem tail_base_charge {k : ℕ} (R : Regime A k) (hm : 5 ≤ m)
    (ht : 0.066 < D.r (m - 1)) {i : ℕ} (hi : i < m) (hi4 : 4 ≤ i) :
    charge A 0.066 ≤ D.δ i := by
  have h := min_charge_le (by linarith [R.A_lower] : 0.15 ≤ A)
    (ht.le.trans (D.minimum_le hi)) (D.tail_coarse_cap hm hi hi4)
  rw [min_eq_left R.tail_end_charge] at h
  exact h.trans (D.lower i hi)

theorem fourth_cap {k : ℕ} (R : Regime A k) (hm : 5 ≤ m) (hkm : 3 + k ≤ m)
    (ht : 0.066 < D.r (m - 1)) : D.r 3 ≤ 0.42 := by
  by_contra! h4
  have hk : 2 ≤ k := R.k_lower
  have hd : 0 < A - 0.15 := by linarith [R.A_lower]
  have hs : 0 < threshold A := div_pos (by norm_num) hd
  have hds : (A - 0.15) * threshold A = 0.415 := by
    unfold threshold
    field_simp
  have hcoef : 0 ≤ clipCoeff A := by unfold clipCoeff; positivity
  have hfirst : ∀ i < 4,
      clipCoeff A * ((threshold A) ^ 2 - D.r i ^ 2) ≤ D.δ i := by
    intro i hi
    have hi' : i < m := by omega
    exact clipped_charge hd hs (by norm_num)
      (h4.le.trans (D.radius_le (by omega : 3 < m) (by omega)))
      hds (D.nonneg i hi') (D.lower i hi')
  have hf := Finset.sum_le_sum (fun i hi => hfirst i (Finset.mem_range.mp hi))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hf
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat] at hf
  have htailnorm : (k - 1 : ℕ) * (0.066 : ℝ) ^ 2 ≤
      ∑ i ∈ Finset.range (k - 1), D.r (4 + i) ^ 2 := by
    have hterm : ∀ i < k - 1, (0.066 : ℝ) ^ 2 ≤ D.r (4 + i) ^ 2 := by
      intro i hi
      have hi' : 4 + i < m := by omega
      have hr := ht.trans_le (D.minimum_le hi')
      nlinarith
    simpa using Finset.sum_le_sum (fun i hi => hterm i (Finset.mem_range.mp hi))
  have hn := D.prefix_block_norm (by omega : 4 + (k - 1) ≤ m)
  have hnm : (∑ i ∈ Finset.range 4, D.r i ^ 2) ≤
      1 - (k - 1 : ℕ) * (0.066 : ℝ) ^ 2 := by linarith
  have hf' := mul_le_mul_of_nonneg_left (sub_le_sub_left hnm (4 * (threshold A) ^ 2)) hcoef
  have htbudget : (k - 1 : ℕ) * charge A 0.066 ≤
      ∑ i ∈ Finset.range (k - 1), D.δ (4 + i) := by
    have hterm : ∀ i < k - 1, charge A 0.066 ≤ D.δ (4 + i) := by
      intro i hi
      exact D.tail_base_charge R hm ht (by omega) (by omega)
    simpa using Finset.sum_le_sum (fun i hi => hterm i (Finset.mem_range.mp hi))
  have hb := D.prefix_block_budget (by omega : 4 + (k - 1) ≤ m)
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    norm_num
  rw [hcast] at hf' htbudget
  have hmarg := R.four_margin
  nlinarith

theorem tail_cap {k : ℕ} (R : Regime A k) (hm : 5 ≤ m) (hkm : 3 + k ≤ m)
    (ht : 0.066 < D.r (m - 1)) {i : ℕ} (hi : i < m) (hi3 : 3 ≤ i) :
    D.r i ≤ 0.42 :=
  (D.radius_le hi hi3).trans (D.fourth_cap R hm hkm ht)

theorem minimum_charge_bound {k : ℕ} (R : Regime A k) (hm : 5 ≤ m)
    (hkm : 3 + k ≤ m) (ht : 0.066 < D.r (m - 1)) :
    (k : ℝ) * charge A (D.r (m - 1)) ≤ 1 - A := by
  have hterm : ∀ i < k,
      min (charge A (D.r (m - 1))) (charge A 0.42) ≤ D.δ (3 + i) := by
    intro i hi
    have hi' : 3 + i < m := by omega
    exact (min_charge_le (by linarith [R.A_lower] : 0.15 ≤ A)
      (D.minimum_le hi') (D.tail_cap R hm hkm ht hi' (by omega))).trans (D.lower _ hi')
  have hs := Finset.sum_le_sum (fun i hi => hterm i (Finset.mem_range.mp hi))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  have hb := D.block_budget hkm
  by_cases h : charge A (D.r (m - 1)) ≤ charge A 0.42
  · rw [min_eq_left h] at hs
    exact hs.trans hb
  · rw [min_eq_right (le_of_not_ge h)] at hs
    linarith [R.cap_charge]

theorem minimum_le_root {k : ℕ} (R : Regime A k) (hm : 5 ≤ m)
    (hkm : 3 + k ≤ m) (ht : 0.066 < D.r (m - 1)) :
    D.r (m - 1) ≤ smallRoot A k := by
  have hb := D.minimum_charge_bound R hm hkm ht
  have hcap := D.tail_cap R hm hkm ht (by omega : m - 1 < m) (by omega : 3 ≤ m - 1)
  have hd : 0 ≤ A - 0.15 := by linarith [R.A_lower]
  have hk : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) R.k_lower)
  by_contra! h
  have hslope : 0 < 0.415 - (A - 0.15) * (D.r (m - 1) + smallRoot A k) := by
    have hmul := mul_le_mul_of_nonneg_left hcap hd
    linarith [R.root_slope]
  have hprod := mul_pos (sub_pos.mpr h) hslope
  have hcharge : charge A (smallRoot A k) < charge A (D.r (m - 1)) := by
    dsimp [charge]
    nlinarith
  have hmul := mul_lt_mul_of_pos_left hcharge hk
  linarith [R.root_eq]

theorem tail_charge {k : ℕ} (R : Regime A k) (hm : 5 ≤ m) (hkm : 3 + k ≤ m)
    (ht : 0.066 < D.r (m - 1)) {i : ℕ} (hi : i < m) (hi3 : 3 ≤ i) :
    charge A (D.r (m - 1)) ≤ D.δ i := by
  have hbudget := D.minimum_charge_bound R hm hkm ht
  have hk : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) R.k_lower)
  have hcharge : charge A (D.r (m - 1)) ≤ charge A 0.42 := by
    have h := (lt_of_le_of_lt hbudget R.cap_charge)
    nlinarith
  have h := min_charge_le (by linarith [R.A_lower] : 0.15 ≤ A)
    (D.minimum_le hi) (D.tail_cap R hm hkm ht hi hi3)
  rw [min_eq_left hcharge] at h
  exact h.trans (D.lower i hi)

theorem third_large {k : ℕ} (R : Regime A k) (hm : 5 ≤ m) (hkm : 3 + k ≤ m)
    (ht : 0.066 < D.r (m - 1)) : 2.6 * D.r (m - 1) < D.r 2 ^ 2 := by
  let t := D.r (m - 1)
  let t₀ := smallRoot A k
  have ht0 : 0 < t := by dsimp [t]; linarith
  have htroot : t ≤ t₀ := D.minimum_le_root R hm hkm ht
  have htrootpos : 0 < t₀ := by dsimp [t₀]; linarith [R.root_lower]
  have hd : 0 < A - 0.15 := by linarith [R.A_lower]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have htlt : t₀ < 0.12 := R.root_upper
  have he_inc : charge A 0.066 ≤ charge A t := by
    have hmul := mul_le_mul_of_nonneg_left (show 0.066 + t ≤ 0.42 + t₀ by linarith) hd.le
    have hslope : 0 ≤ 0.415 - (A - 0.15) * (t + 0.066) := by
      linarith [R.root_slope]
    have hprod := mul_nonneg (show 0 ≤ t - 0.066 by dsimp [t]; linarith) hslope
    dsimp [charge]
    nlinarith
  have hfst : 1 - A < charge A 0.23 + (k : ℝ) * charge A t := by
    have hm := mul_le_mul_of_nonneg_left he_inc hk
    linarith [R.third_margin]
  have hspos : 0 < threshold A := div_pos (by norm_num) hd
  have hslopeeq : (A - 0.15) * threshold A = 0.415 := by
    unfold threshold
    field_simp
  have hsqrtpos : 0 < Real.sqrt (2.6 * t₀) := Real.sqrt_pos.mpr (by positivity)
  have hsqrtsq := Real.sq_sqrt (show 0 ≤ 2.6 * t₀ by positivity)
  have hsqrtlt : Real.sqrt (2.6 * t₀) < threshold A := by
    have hcap := R.root_cap
    dsimp [t₀] at hsqrtsq ⊢
    nlinarith
  have hepos : 0 < charge A (Real.sqrt (2.6 * t₀)) := by
    have hp := mul_pos hd (sub_pos.mpr hsqrtlt)
    have hp' := mul_pos hsqrtpos hp
    dsimp [charge]
    nlinarith
  have hend : 1 - A < finalBudget A k t₀ := by
    dsimp [finalBudget]
    linarith [R.root_eq]
  have hlower := (finalBudget_concave (by linarith [R.A_lower] : 0.15 ≤ A) hk).min_le_of_mem_Icc (by norm_num : (0.066 : ℝ) ∈ Set.Ici 0)
      (show t₀ ∈ Set.Ici 0 by exact htrootpos.le) (show t ∈ Set.Icc 0.066 t₀ by exact ⟨ht.le, htroot⟩)
  have hsnd : 1 - A < finalBudget A k t :=
    lt_of_lt_of_le (lt_min R.final_margin hend) hlower
  by_contra! hthird
  have hthirdpos := D.pos 2 (by omega)
  have hthirdlow := third_radius_gt hthirdpos (D.first_two_cap (by omega))
    (D.common_charge (by omega) R.A_lower)
  have hsqrt := Real.sq_sqrt (show 0 ≤ 2.6 * t by positivity)
  have hthirdhi : D.r 2 ≤ Real.sqrt (2.6 * t) := by
    nlinarith [Real.sqrt_nonneg (2.6 * t)]
  have hthirdcharge := (min_charge_le (by linarith [R.A_lower] : 0.15 ≤ A)
    hthirdlow.le hthirdhi).trans (D.lower 2 (by omega))
  have htailterm : ∀ i < k, charge A t ≤ D.δ (3 + i) := by
    intro i hi
    exact D.tail_charge R hm hkm ht (by omega) (by omega)
  have htail := Finset.sum_le_sum (fun i hi => htailterm i (Finset.mem_range.mp hi))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htail
  have hb := D.prefix_block_budget hkm
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hb
  have h0 := D.nonneg 0 (by omega)
  have h1 := D.nonneg 1 (by omega)
  dsimp [finalBudget] at hsnd
  rcases le_total (charge A 0.23) (charge A (Real.sqrt (2.6 * t))) with h | h
  · rw [min_eq_left h] at hthirdcharge
    linarith
  · rw [min_eq_right h] at hthirdcharge
    linarith

theorem incompatible {k : ℕ} (R : Regime A k) (hm : 5 ≤ m) (hkm : 3 + k ≤ m)
    (hdet₁ : (D.r 2 ^ 2 - D.r (m - 1) ^ 2) *
      (D.r 0 ^ 2 + D.r 1 ^ 2 - D.r 2 ^ 2 - 2 * D.r (m - 1) ^ 2) ≤
        8 * (3 / Real.pi) ^ 2 * D.r (m - 1) ^ 2)
    (hdet₂ : (3 / 2 : ℝ) * (D.r 2 ^ 2 - D.r (m - 1) ^ 2) ^ 2 ≤
      10 * (3 / Real.pi) ^ 2 * D.r (m - 1) ^ 2) : False := by
  have ht := D.minimum_lower hm R.A_lower hdet₁
  have htroot := D.minimum_le_root R hm hkm ht
  have ht12 := lt_of_le_of_lt htroot R.root_upper
  exact final_contradiction (by linarith : 0 < D.r (m - 1)) ht12
    (D.third_large R hm hkm ht) hdet₂

end RadiusData

theorem scalar_incompatibility {m : ℕ} (hm : 5 ≤ m) (r P : ℕ → ℝ)
    (hpos : ∀ i < m, 0 < r i) (hordered : AntitoneOn r (Set.Iio m))
    (hcap : ∀ i < m, r i ≤ 2 / 3)
    (hnorm : ∑ i ∈ Finset.range m, r i ^ 2 = 1)
    (hprob : ∑ i ∈ Finset.range m, P i = 1)
    (hquad : ∀ i < m, (if m = 5 then (0.929 : ℝ) else 0.884) * r i ^ 2 ≤ P i)
    (hlin : ∀ i < m, 0.415 * r i + 0.15 * r i ^ 2 ≤ P i)
    (hdet₁ : (r 2 ^ 2 - r (m - 1) ^ 2) *
      (r 0 ^ 2 + r 1 ^ 2 - r 2 ^ 2 - 2 * r (m - 1) ^ 2) ≤
        8 * (3 / Real.pi) ^ 2 * r (m - 1) ^ 2)
    (hdet₂ : (3 / 2 : ℝ) * (r 2 ^ 2 - r (m - 1) ^ 2) ^ 2 ≤
      10 * (3 / Real.pi) ^ 2 * r (m - 1) ^ 2) : False := by
  let A : ℝ := if m = 5 then 0.929 else 0.884
  let D : RadiusData m A := {
    r := r
    δ := fun i => P i - A * r i ^ 2
    pos := hpos
    ordered := hordered
    cap := hcap
    norm := hnorm
    nonneg := fun i hi => sub_nonneg.mpr (hquad i hi)
    lower := by intro i hi; dsimp [charge]; linarith [hlin i hi]
    budget := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hnorm, hprob, mul_one] }
  by_cases hm5 : m = 5
  · have hR : Regime A 2 := by simpa [A, hm5] using regime_five
    exact D.incompatible hR hm (by omega) hdet₁ hdet₂
  · have hR : Regime A 3 := by simpa [A, hm5] using regime_six
    exact D.incompatible hR hm (by omega) hdet₁ hdet₂

end Scalar

end GaussianPropeller

end OAI
end ScalarSec

-- ===== SmallCell =====
section SmallCellSec

namespace OAI

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open Metric
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace

namespace GaussianPropeller.Reduction
open OneCell
variable {d:ℕ}

lemma sqrt_threshold {C:ℝ} (hC:9/(8*Real.pi)<C) :
    (3/2:ℝ)*gaussianConst < Real.sqrt C := by
  have hCp:0<C := (by positivity : (0:ℝ)<9/(8*Real.pi)).trans hC
  have hc0:0≤gaussianConst := by unfold gaussianConst; positivity
  have hc2:gaussianConst^2=1/(2*Real.pi) := by
    rw [gaussianConst,inv_pow,Real.sq_sqrt (by positivity),one_div]
  apply (sq_lt_sq₀ (by positivity : 0≤(3/2:ℝ)*gaussianConst) (Real.sqrt_nonneg C)).mp
  rw [mul_pow,hc2,Real.sq_sqrt hCp.le]
  have he : (3/2:ℝ)^2*(1/(2*Real.pi))=9/(8*Real.pi) := by field_simp; ring
  rwa [he]

lemma minimal_cap_three {A:Fin 4→Set (Space d)} (hA:MinimalOptimal A)
    (hC:9/(8*Real.pi)<value A) (hall:∀ j,gaussian d (A j)≠0) (i:Fin 4) :
    ‖centroid (A i)‖/Real.sqrt (value A) ≤
      (8/3:ℝ)*(gaussian d).real (A i)*(1-(gaussian d).real (A i)) := by
  have hCp:0<value A := (by positivity : (0:ℝ)<9/(8*Real.pi)).trans hC
  obtain ⟨K,hK,hcone,hP,hM⟩ := minimal_span_cone (n:=2) hA hCp hall i (by norm_num)
  have hp := active_probability_mem (by norm_num) hA hCp (hall i)
  have hb := Cap.cone_three K hK hcone (by change (gaussian 3).real K∈Set.Ioo (0:ℝ) 1; rw [hP]; exact ⟨hp.1,by linarith only [hp.2]⟩)
    (by change (gaussian 3).real K≤1/2; rw [hP]; exact hp.2)
  change (∫ x, K.indicator (fun x:Space 3=>x 0) x ∂gaussian 3) ≤
    4*gaussianConst*(gaussian 3).real K*(1-(gaussian 3).real K) at hb
  rw [hP,hM] at hb
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hCp)).mpr
  have hs := sqrt_threshold hC
  have hh := mul_le_mul_of_nonneg_right (show 4*gaussianConst ≤ (8/3:ℝ)*Real.sqrt (value A) by linarith only [hs])
    (show 0≤(gaussian d).real (A i)*(1-(gaussian d).real (A i)) by exact mul_nonneg hp.1.le (by linarith only [hp.2]))
  nlinarith only [hb,hh]

lemma minimal_cap_four {A:Fin 5→Set (Space d)} (hA:MinimalOptimal A)
    (hC:9/(8*Real.pi)<value A) (hall:∀ j,gaussian d (A j)≠0) (i:Fin 5) :
    (929/1000:ℝ)*(‖centroid (A i)‖/Real.sqrt (value A))^2 ≤ (gaussian d).real (A i) := by
  have hCp:0<value A := (by positivity : (0:ℝ)<9/(8*Real.pi)).trans hC
  obtain ⟨K,hK,hcone,hP,hM⟩ := minimal_span_cone (n:=3) hA hCp hall i (by norm_num)
  have hp := active_probability_mem (by norm_num) hA hCp (hall i)
  have hb := Cap.cone_four K hK hcone (by change 0<(gaussian 4).real K; rw [hP]; exact hp.1)
    (by change 0≤∫ x, K.indicator (fun x:Space 4=>x 0) x ∂gaussian 4; rw [hM]; positivity)
  change (∫ x, K.indicator (fun x:Space 4=>x 0) x ∂gaussian 4)^2 ≤
    (963/2500:ℝ)*(gaussian 4).real K at hb
  rw [hP,hM] at hb
  have hn:(963/2500:ℝ)*(929/1000)<9/(8*Real.pi) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith only [Real.pi_lt_d6]
  have hh:=mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ)≤929/1000)
  have hc:=mul_le_mul_of_nonneg_right (hn.trans hC).le hp.1.le
  rw [div_pow,Real.sq_sqrt hCp.le,←mul_div_assoc]
  apply (div_le_iff₀ hCp).mpr
  nlinarith only [hh,hc]

end GaussianPropeller.Reduction

end OAI
end SmallCellSec

-- ===== FourCells =====
section FourCellsSec

namespace OAI

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open Metric
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace

namespace GaussianPropeller.Reduction
open FourCertificates ProbabilityBounds
open scoped RealInnerProductSpace
variable {d:ℕ}

lemma triangle_gram (u v w : Space d) (hs:u+v+w=0) :
    let D:=‖u‖^2*‖v‖^2-⟪u,v⟫^2
    D=‖u‖^2*‖w‖^2-⟪u,w⟫^2 ∧ D=‖v‖^2*‖w‖^2-⟪v,w⟫^2 ∧
    4*D=(‖u‖^2+‖v‖^2+‖w‖^2)^2-2*(‖u‖^4+‖v‖^4+‖w‖^4) := by
  have hw:w=-(u+v) := eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using hs)
  subst w
  simp only [norm_neg,norm_add_sq_real,inner_neg_right,inner_add_right,real_inner_self_eq_norm_sq,
    real_inner_comm u v]
  constructor
  · ring
  constructor
  · ring
  · have h4:‖u+v‖^4=(‖u‖^2+‖v‖^2+2*⟪u,v⟫)^2 := by rw [show (4:ℕ)=2*2 by rfl,pow_mul,norm_add_sq_real]; ring
    rw [h4]
    ring

lemma residual_fourth_le (x y:Space d) (hx:x≠0) :
    ‖residualVector x y‖^4≤‖y‖^4 := by
  have h:=residual_norm_sq (z:=x) (y:=y) hx
  have hle:‖residualVector x y‖^2≤‖y‖^2 := by nlinarith only [h,mul_nonneg (sq_nonneg (residualCoefficient x y)) (sq_nonneg ‖x‖)]
  have hh: (‖residualVector x y‖^2)^2≤(‖y‖^2)^2 := (sq_le_sq₀ (sq_nonneg _) (sq_nonneg _)).mpr hle
  simpa only [←pow_mul] using hh

lemma four_incompatibility (z:Fin 4→Space d) (P:Fin 4→ℝ)
    (hsum:∑ j,z j=0) (hnorm:∑ j,‖z j‖^2=1)
    (hpos:∀ j,z j≠0) (horder:Antitone (fun j=>‖z j‖))
    (hneg:Pairwise (fun j l=>⟪z j,z l⟫<0)) (hcap:∀ j,‖z j‖≤2/3)
    (hprob:∑ j,P j=1) (hPh:∀ j,P j≤1/2)
    (hcap3:∀ j,‖z j‖≤(8/3:ℝ)*P j*(1-P j))
    (hlin:∀ j,0.415*‖z j‖+0.15*‖z j‖^2≤P j)
    (hloss:∀ j,∃ x≥(0:ℝ),p x=P j ∧
      (9/(8*Real.pi))*‖z j‖^2/(1+Real.sqrt (1-(4/3:ℝ)*‖z j‖^2))≤loss x)
    (hpair:∀ i j l, i≠j → i≠l →
      ‖residualVector (z i) (z j)‖^2*‖residualVector (z i) (z l)‖^2-
      ⟪residualVector (z i) (z j),residualVector (z i) (z l)⟫^2≤
      (3/Real.pi)^2*‖z i‖^2*(1+residualCoefficient (z i) (z j))^2*
      (1+residualCoefficient (z i) (z l))^2) : False := by
  have hn:‖z 0‖^2+‖z 1‖^2+‖z 2‖^2+‖z 3‖^2=1 := by
    simpa [Fin.sum_univ_succ,add_assoc] using hnorm
  have hp:P 0+P 1+P 2+P 3=1 := by simpa [Fin.sum_univ_succ,add_assoc] using hprob
  have hq:∀ j,‖z j‖^2≤(2/3:ℝ)^2 := fun j=>(sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr (hcap j)
  have hquartic:∀ j, (147/500:ℝ)≤‖z j‖ → quartic ‖z j‖≤P j := by
    intro j hj
    by_cases ht:‖z j‖≤79/200
    · obtain ⟨x,hx,hpx,hl⟩:=hloss j
      rw [←hpx]
      exact (quartic_of_loss ⟨hj,ht⟩ hx hl).le
    · exact quartic_from_cap ⟨(le_of_not_ge ht),(hcap j)⟩ (hPh j) (hcap3 j)
  by_cases ht:‖z 3‖≤39/250
  · have ht2:‖z 3‖^2≤(39/250:ℝ)^2 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr ht
    have h0:(147/500:ℝ)≤‖z 0‖ := by nlinarith only [hn,hq 1,hq 2,ht2,norm_nonneg (z 0)]
    have h1:(147/500:ℝ)≤‖z 1‖ := by nlinarith only [hn,hq 0,hq 2,ht2,norm_nonneg (z 1)]
    have h2:(147/500:ℝ)≤‖z 2‖ := by nlinarith only [hn,hq 0,hq 1,ht2,norm_nonneg (z 2)]
    let a:=residualCoefficient (z 3) (z 0)
    let b:=residualCoefficient (z 3) (z 1)
    let c:=residualCoefficient (z 3) (z 2)
    let u:=residualVector (z 3) (z 0)
    let v:=residualVector (z 3) (z 1)
    let w:=residualVector (z 3) (z 2)
    have ha:0≤a := (residualCoefficient_pos (hneg (by decide : (3:Fin 4)≠0))).le
    have hb:0≤b := (residualCoefficient_pos (hneg (by decide : (3:Fin 4)≠1))).le
    have hc:0≤c := (residualCoefficient_pos (hneg (by decide : (3:Fin 4)≠2))).le
    have habc:a+b+c=1 := by
      have hh:=residual_coefficient_sum z hsum 3 (hpos 3)
      have he:(Finset.univ.erase (3:Fin 4))={0,1,2} := by decide
      rw [he] at hh
      simpa [a,b,c,Finset.sum_insert,add_assoc] using hh
    have hs:u+v+w=0 := by
      have hh:=residual_sum z hsum 3 (hpos 3)
      have he:(Finset.univ.erase (3:Fin 4))={0,1,2} := by decide
      rw [he] at hh
      simpa [u,v,w,Finset.sum_insert,add_assoc] using hh
    obtain ⟨hD1,hD2,hD3⟩:=triangle_gram u v w hs
    have hu:‖u‖^2=‖z 0‖^2-a^2*‖z 3‖^2 := residual_norm_sq (hpos 3)
    have hv:‖v‖^2=‖z 1‖^2-b^2*‖z 3‖^2 := residual_norm_sq (hpos 3)
    have hw:‖w‖^2=‖z 2‖^2-c^2*‖z 3‖^2 := residual_norm_sq (hpos 3)
    have hH:‖u‖^2+‖v‖^2+‖w‖^2=1-‖z 3‖^2-(a^2+b^2+c^2)*‖z 3‖^2 := by
      nlinarith only [hu,hv,hw,hn]
    have he0:=hquartic 0 h0
    have he1:=hquartic 1 h1
    have he2:=hquartic 2 h2
    unfold quartic at he0 he1 he2
    have hV:(3/5:ℝ)*(‖u‖^4+‖v‖^4+‖w‖^4)≤(10003/40000:ℝ)-(83/200:ℝ)*‖z 3‖+(81/250:ℝ)*‖z 3‖^2 := by
      nlinarith only [he0,he1,he2,hlin 3,hn,hp,
        residual_fourth_le (z 3) (z 0) (hpos 3),residual_fourth_le (z 3) (z 1) (hpos 3),residual_fourth_le (z 3) (z 2) (hpos 3)]
    apply FourAlgebra.small_exclusion ⟨norm_nonneg _,ht⟩ ha hb hc habc hH hV hD3
    · exact hpair 3 0 1 (by decide) (by decide)
    · rw [hD1]; exact hpair 3 0 2 (by decide) (by decide)
    · rw [hD2]; exact hpair 3 1 2 (by decide) (by decide)
  have htlo:(39/250:ℝ)≤‖z 3‖ := (lt_of_not_ge ht).le
  have hmin:∀ j, ‖z 3‖≤‖z j‖ := fun j=>horder (show j≤3 by omega)
  have haff:∀ j,affine ‖z j‖≤P j := fun j=> affine_from_cap ⟨htlo.trans (hmin j),hcap j⟩ (hPh j) (hcap3 j)
  have ha0:=haff 0; have ha1:=haff 1; have ha2:=haff 2
  unfold affine at ha0 ha1 ha2
  by_cases ht18:‖z 3‖≤9/50
  · obtain ⟨x,hx,hpx,hl⟩:=hloss 3
    have hsmall:=small_of_loss ⟨htlo,ht18⟩ hx hl
    rw [hpx] at hsmall
    unfold small at hsmall
    have hprod:=mul_nonneg (sub_nonneg.mpr htlo) (sub_nonneg.mpr ht18)
    nlinarith only [ha0,ha1,ha2,hsmall,hn,hp,hprod,htlo,ht18]
  by_cases ht40:‖z 3‖≤2/5
  · have hlo:(9/50:ℝ)≤‖z 3‖ := (lt_of_not_ge ht18).le
    have hprod:=mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr ht40)
    nlinarith only [ha0,ha1,ha2,hlin 3,hn,hp,hprod,hlo,ht40]
  have hlarge:∀ j,large ‖z j‖≤P j := by
    intro j
    have hj:(2/5:ℝ)≤‖z j‖ := (le_of_not_ge ht40).trans (hmin j)
    by_cases hj525:‖z j‖≤21/40
    · obtain ⟨x,hx,hpx,hl⟩:=hloss j
      rw [←hpx]
      exact (large_of_loss ⟨hj,hj525⟩ hx hl).le
    · exact large_from_cap ⟨le_of_not_ge hj525,hcap j⟩ (hPh j) (hcap3 j)
  have hl0:=hlarge 0; have hl1:=hlarge 1; have hl2:=hlarge 2; have hl3:=hlarge 3
  unfold large at hl0 hl1 hl2 hl3
  nlinarith only [hl0,hl1,hl2,hl3,hn,hp]

end GaussianPropeller.Reduction

end OAI
end FourCellsSec

-- ===== Configuration =====
section ConfigurationSec

namespace OAI

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open Metric
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace

namespace GaussianPropeller.Reduction
open OneCell ProbabilityBounds
open scoped RealInnerProductSpace

structure Configuration (d k:ℕ) where
  z : Fin k→Space d
  P : Fin k→ℝ
  zero : ∑ j,z j=0
  norm : ∑ j,‖z j‖^2=1
  pos : ∀ j,z j≠0
  order : Antitone (fun j=>‖z j‖)
  obtuse : Pairwise (fun j l=>⟪z j,z l⟫<0)
  cap : ∀ j,‖z j‖≤2/3
  probability : ∑ j,P j=1
  half : ∀ j,P j≤1/2
  quadratic : ∀ j,(if k=5 then (0.929:ℝ) else 0.884)*‖z j‖^2≤P j
  linear : ∀ j,0.415*‖z j‖+0.15*‖z j‖^2≤P j
  pair : ∀ i j l, i≠j → i≠l →
      ‖residualVector (z i) (z j)‖^2*‖residualVector (z i) (z l)‖^2-
      ⟪residualVector (z i) (z j),residualVector (z i) (z l)⟫^2≤
      (3/Real.pi)^2*‖z i‖^2*(1+residualCoefficient (z i) (z j))^2*
      (1+residualCoefficient (z i) (z l))^2
  cap3 : k=4 → ∀ j,‖z j‖≤(8/3:ℝ)*P j*(1-P j)
  loss4 : k=4 → ∀ j,∃ x≥(0:ℝ),p x=P j ∧
      (9/(8*Real.pi))*‖z j‖^2/(1+Real.sqrt (1-(4/3:ℝ)*‖z j‖^2))≤loss x

variable {d k:ℕ} [NeZero k]

lemma exists_configuration (hk:2≤k) {A:Fin k→Set (Space d)} (hA:MinimalOptimal A)
    (hC:9/(8*Real.pi)<value A) (hall:∀ j,gaussian d (A j)≠0) :
    Nonempty (Configuration d k) := by
  classical
  have hCp:0<value A := (by positivity : (0:ℝ)<9/(8*Real.pi)).trans hC
  have hs:0<(Real.sqrt (value A))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hCp)
  let v:Fin k→Space d := fun j=>(Real.sqrt (value A))⁻¹•centroid (A j)
  let σ:=_root_.Tuple.sort (fun j=> -‖v j‖)
  let z:Fin k→Space d := fun j=>v (σ j)
  let P:Fin k→ℝ := fun j=>(gaussian d).real (A (σ j))
  have hr:∀ j,‖v j‖=‖centroid (A j)‖/Real.sqrt (value A) := by
    intro j
    dsimp [v]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    ring
  have hz:∀ j,‖z j‖=‖centroid (A (σ j))‖/Real.sqrt (value A) := fun j=>hr (σ j)
  refine ⟨{z:=z,P:=P,zero:=?_,norm:=?_,pos:=?_,order:=?_,obtuse:=?_,cap:=?_,
            probability:=?_,half:=?_,quadratic:=?_,linear:=?_,pair:=?_,cap3:=?_,loss4:=?_}⟩
  · dsimp [z]
    rw [Equiv.sum_comp σ]
    simp only [v,←Finset.smul_sum,sum_centroid_eq_zero hA.1.1,smul_zero]
  · dsimp [z]
    rw [Equiv.sum_comp σ (fun j => ‖v j‖^2)]
    simp_rw [hr,div_pow,Real.sq_sqrt hCp.le]
    rw [←Finset.sum_div]
    change value A/value A=1
    exact div_self hCp.ne'
  · intro j
    exact smul_ne_zero hs.ne' (active_centroid_ne_zero hA hCp (hall (σ j)))
  · intro i j hij
    have hh:=_root_.Tuple.monotone_sort (fun j=> -‖v j‖) hij
    exact neg_le_neg_iff.mp hh
  · intro i j hij
    change ⟪(Real.sqrt (value A))⁻¹•centroid (A (σ i)),(Real.sqrt (value A))⁻¹•centroid (A (σ j))⟫<0
    rw [real_inner_smul_left,real_inner_smul_right]
    exact mul_neg_of_pos_of_neg hs (mul_neg_of_pos_of_neg hs
      (negative_inner_of_minimal hA (σ.injective.ne hij) (hall _) (hall _)))
  · intro j
    rw [hz]
    exact (normalized_centroid_lt_two_thirds (hA.1.1.1 _) hC).le
  · dsimp [P]
    rw [Equiv.sum_comp σ (fun j => (gaussian d).real (A j))]
    exact sum_cell_probability hA.1.1
  · intro j
    exact (active_probability_mem hk hA hCp (hall (σ j))).2
  · intro j
    rw [hz]
    by_cases hk5:k=5
    · subst k
      convert minimal_cap_four hA hC hall (σ j) using 1
      norm_num [P]
    · simp only [if_neg hk5]
      convert normalized_cell_probability (hA.1.1.1 (σ j)) hC using 1 <;>
        norm_num [P,centroid,gaussian]
  · intro j
    rw [hz]
    exact (minimal_linear_quadratic hk hA hC hall (σ j)).le
  · intro i j l hij hil
    exact normalized_tuple_pair hA hC hall (σ.injective.ne hij) (σ.injective.ne hil)
  · intro hk4 j
    subst k
    rw [hz]
    exact minimal_cap_three hA hC hall (σ j)
  · intro hk4 j
    subst k
    rw [hz]
    obtain ⟨x,hx,hpx,hl⟩:=minimal_loss_constraint (by norm_num) hA hC hall (σ j)
    refine ⟨x,hx,hpx,le_trans ?_ hl⟩
    norm_num only [Nat.cast_ofNat] at hl ⊢
    apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC.le (sq_nonneg _)) (by positivity)

end GaussianPropeller.Reduction

end OAI
end ConfigurationSec

-- ===== Elimination =====
section EliminationSec

namespace OAI

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open Metric
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace

namespace GaussianPropeller.Reduction.Configuration
variable {d k:ℕ}

lemma impossible_five_or_more (D:Configuration d k) (hk:5≤k) : False := by
  classical
  let r:ℕ→ℝ := fun i=>if hi:i<k then ‖D.z ⟨i,hi⟩‖ else 0
  let P:ℕ→ℝ := fun i=>if hi:i<k then D.P ⟨i,hi⟩ else 0
  have hr:∀ i:Fin k,r i=‖D.z i‖ := by intro i; simp [r,i.isLt]
  have hp:∀ i:Fin k,P i=D.P i := by intro i; simp [P,i.isLt]
  have hnorm:∑ i∈Finset.range k,r i^2=1 := by
    rw [Finset.sum_range]
    simpa only [hr] using D.norm
  have hprob:∑ i∈Finset.range k,P i=1 := by
    rw [Finset.sum_range]
    simpa only [hp] using D.probability
  let i:Fin k:=⟨k-1,by omega⟩
  let j:Fin k:=⟨0,by omega⟩
  let l:Fin k:=⟨1,by omega⟩
  let q:Fin k:=⟨2,by omega⟩
  have hdet:=configuration_determinants D.z D.zero D.obtuse i (D.pos i)
    (j:=j) (l:=l) (q:=q) (by dsimp [i,j]; intro h; have:=congrArg Fin.val h; simp at this; omega)
    (by dsimp [i,l]; intro h; have:=congrArg Fin.val h; simp at this; omega)
    (by dsimp [i,q]; intro h; have:=congrArg Fin.val h; simp at this; omega)
    (by simp [j,l,Fin.ext_iff]) (by simp [j,q,Fin.ext_iff]) (by simp [l,q,Fin.ext_iff])
    (D.order (by simp [j,q])) (D.order (by simp [l,q]))
    (D.order (by change 2≤k-1; omega)) (D.pair i)
  apply Scalar.scalar_incompatibility hk r P
  · intro a ha
    simp only [r,dif_pos ha]
    exact norm_pos_iff.mpr (D.pos _)
  · intro a ha b hb hab
    simp only [Set.mem_Iio] at ha hb
    simp only [r,dif_pos ha,dif_pos hb]
    exact D.order (show (⟨a,ha⟩:Fin k)≤⟨b,hb⟩ from hab)
  · intro a ha
    simpa only [r,dif_pos ha] using D.cap ⟨a,ha⟩
  · exact hnorm
  · exact hprob
  · intro a ha
    simpa only [r,P,dif_pos ha] using D.quadratic ⟨a,ha⟩
  · intro a ha
    simpa only [r,P,dif_pos ha] using D.linear ⟨a,ha⟩
  · simpa only [r,dif_pos (show 0<k by omega),dif_pos (show 1<k by omega),
      dif_pos (show 2<k by omega),dif_pos (show k-1<k by omega),i,j,l,q] using hdet.1
  · simpa only [r,dif_pos (show 2<k by omega),dif_pos (show k-1<k by omega),i,q] using hdet.2

lemma impossible_four (D:Configuration d 4) : False :=
  four_incompatibility D.z D.P D.zero D.norm D.pos D.order D.obtuse D.cap
    D.probability D.half (D.cap3 rfl) D.linear (D.loss4 rfl) D.pair

end GaussianPropeller.Reduction.Configuration

namespace GaussianPropeller.Reduction
variable {d k:ℕ}

lemma remove_null_partition {A:Fin (k+1)→Set (Space d)} (hA:IsPartition A)
    (i:Fin (k+1)) (hi:gaussian d (A i)=0) :
    IsPartition (fun j:Fin k=>A (i.succAbove j)) := by
  constructor
  · intro j; exact hA.1 _
  have hn:∀ᵐ x∂gaussian d,x∉A i := by
    exact (ae_iff.mpr (by simpa using hi))
  filter_upwards [hA.2,hn] with x hx hxi
  obtain ⟨j,hj,huniq⟩:=hx
  have hji:j≠i := by intro hh; subst j; contradiction
  obtain ⟨a,ha⟩:=Fin.exists_succAbove_eq hji
  refine ⟨a,?_,?_⟩
  · simpa only [ha] using hj
  · intro b hb
    apply Fin.succAbove_right_injective
    exact (huniq _ hb).trans ha.symm

lemma remove_null_value {A:Fin (k+1)→Set (Space d)} (i:Fin (k+1))
    (hi:gaussian d (A i)=0) : value (fun j:Fin k=>A (i.succAbove j))=value A := by
  unfold value
  rw [Fin.sum_univ_succAbove (fun j=>‖centroid (A j)‖^2) i,centroid_eq_zero_of_null hi]
  simp

lemma partition_bound_small {A:Fin k→Set (Space d)} (hk:k≤3) (hA:IsPartition A) :
    value A≤9/(8*Real.pi) := by
  have he:∃ B:Fin 3→Set (Space d), IsPartition B ∧ value B=value A := by
    have hc:∀ m, k ≤ m → ∃ B:Fin m→Set (Space d), IsPartition B ∧ value B=value A := by
      intro m hm
      induction m,hm using Nat.le_induction with
      | base => exact ⟨A,hA,rfl⟩
      | succ m hm ih =>
        obtain ⟨B,hB,hv⟩:=ih
        let B' : Fin (m+1) → Set (Space d) := Fin.lastCases ∅ B
        have hp : IsPartition B' := append_empty_partition (A := B) hB
        have he : value B' = value B := append_empty_value B
        exact ⟨B',hp,he.trans hv⟩
    exact hc 3 hk
  obtain ⟨B,hB,hv⟩:=he
  rw [←hv]
  exact three_partition_bound hB

end GaussianPropeller.Reduction

end OAI
end EliminationSec

-- ===== Main =====
section MainSec

namespace OAI

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open Metric
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace

namespace GaussianPropeller.Reduction

theorem all_partition_bound (d:ℕ) (hd:0<d) :
    ∀ k (A:Fin k→Set (Space d)), IsPartition A → value A≤9/(8*Real.pi) := by
  classical
  let : NeZero d := ⟨by omega⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A hA
    by_cases hk:k≤3
    · exact partition_bound_small hk hA
    let : NeZero k := ⟨by omega⟩
    obtain ⟨B,hB⟩:=exists_minimal_optimal (d:=d) (k:=k)
    suffices hb:value B≤9/(8*Real.pi) from (hB.1.2 _ hA).trans hb
    by_contra hn
    have hC:9/(8*Real.pi)<value B := lt_of_not_ge hn
    by_cases hall:∀ j,gaussian d (B j)≠0
    · obtain ⟨D⟩:=exists_configuration (by omega) hB hC hall
      by_cases hk4:k=4
      · subst k
        exact D.impossible_four
      · exact D.impossible_five_or_more (by omega)
    · push Not at hall
      obtain ⟨i,hi⟩:=hall
      cases k with
      | zero => omega
      | succ m =>
        have hp:=remove_null_partition hB.1.1 i hi
        have hv:=ih m (by omega) (fun j=>B (i.succAbove j)) hp
        rw [remove_null_value i hi] at hv
        exact (not_le_of_gt hC) hv

end GaussianPropeller.Reduction

namespace GaussianPropeller

theorem main_bound : MainBound := by
  intro n hn A hA
  exact Reduction.all_partition_bound n (by omega) (n+1) A hA

theorem all_partitions : AllPartitions := by
  constructor
  · intro d k hd hk A hA
    exact Reduction.all_partition_bound d hd k A hA
  · exact Reduction.propeller_attainment

end GaussianPropeller

namespace GaussianPropeller

theorem all_partition_bound_nullMeasurable {d k : ℕ} (hd : 0 < d)
    (A : Fin k → Set (Space d))
    (hA : ∀ i, NullMeasurableSet (A i) (gaussian d))
    (hp : ∀ᵐ x ∂gaussian d, ∃! i, x ∈ A i) :
    value A ≤ 9 / (8 * Real.pi) := by
  let B : Fin k → Set (Space d) := fun i => toMeasurable (gaussian d) (A i)
  have he : ∀ i, B i =ᵐ[gaussian d] A i := fun i => (hA i).toMeasurable_ae_eq
  have hB : IsPartition B := by
    refine ⟨fun i => measurableSet_toMeasurable _ _, ?_⟩
    have hh := ae_all_iff.mpr he
    filter_upwards [hp,hh] with x hx heq
    change ∀ i, (x ∈ B i) = (x ∈ A i) at heq
    obtain ⟨i,hi,hu⟩ := hx
    exact ⟨i,Eq.mpr (heq i) hi,fun j hj => hu j (Eq.mp (heq j) hj)⟩
  rw [←Reduction.value_congr_ae he]
  exact Reduction.all_partition_bound d hd k B hB

theorem main_bound_nullMeasurable (n : ℕ) (hn : 4 ≤ n)
    (A : Fin (n+1) → Set (Space n))
    (hA : ∀ i, NullMeasurableSet (A i) (gaussian n))
    (hp : ∀ᵐ x ∂gaussian n, ∃! i, x ∈ A i) :
    value A ≤ 9 / (8 * Real.pi) :=
  all_partition_bound_nullMeasurable (by omega) A hA hp

end GaussianPropeller

end OAI
end MainSec


