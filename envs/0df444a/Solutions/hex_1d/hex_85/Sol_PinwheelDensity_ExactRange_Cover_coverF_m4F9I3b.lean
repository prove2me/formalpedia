-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.coverF_m4F9I3b
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:36:28.609066+00:00
-- url     : https://prove2.me/submissions/045cabb0-b7c7-45ff-b618-d605fae195e5

import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_e2.hex_41.Def_PinwheelDensity_ExactRange_CoverCodec
import Definitions.hex_23.hex_cd.Def_PinwheelDensity_ExactRange_CoverStrL
import Definitions.hex_0d.hex_13.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_all
import Theorems.hex_c2.hex_fa.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound
import Theorems.hex_58.hex_50.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I3b_all
import Theorems.hex_91.hex_e1.Thm_PinwheelDensity_ExactRange_Cover_coverF_m4F9I3b_c55
import Theorems.hex_59.hex_84.Thm_PinwheelDensity_ExactRange_Cover_coverF_m4F9I3b_c69
import Theorems.hex_d5.hex_69.Thm_PinwheelDensity_ExactRange_Cover_coverF_m4F9I3b_c71
import Theorems.hex_52.hex_02.Thm_PinwheelDensity_ExactRange_Cover_coverF_m4F9I3b_c89
import Theorems.hex_6a.hex_d9.Thm_PinwheelDensity_ExactRange_Cover_coverF_m4F9I3b_c125
import Theorems.hex_9c.hex_4f.Thm_PinwheelDensity_ExactRange_Cover_coverF_m4F9I3b_c311
import Theorems.hex_53.hex_12.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound_gen


section
set_option autoImplicit false

namespace PinwheelDensity.ExactRange.Cover.FS

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover

def SF (Bn Bd : ℕ) (r : List ℚ) : Prop :=
  (r.map fun x => 1 / x).sum ≤ (Bn : ℚ) / Bd + (r.map fun x => 1 / x).headD 0 / 2 →
    RatSchedulable r

def dom2 (n Bn Bd : ℕ) (H : Region) : Dom :=
  ⟨n, Nat.add (Nat.mul (Nat.mul 2 Bn) (H.headD (⟨0, 1, false⟩, ⟨0, 1, false⟩)).2.den)
      (Nat.mul Bd (H.headD (⟨0, 1, false⟩, ⟨0, 1, false⟩)).2.num),
    Nat.mul (Nat.mul 2 Bd) (H.headD (⟨0, 1, false⟩, ⟨0, 1, false⟩)).2.den, false⟩

noncomputable def holesOK (n Bn Bd : ℕ) (bt : BT) (hs : List (Region × CTree)) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun p _ ih => checkTree (dom2 n Bn Bd p.1) bt [] p.2 p.1 && ih) hs

theorem map_recip_recip (d : List ℚ) : ((d.map fun x => 1 / x).map fun x => 1 / x) = d := by
  simp [List.map_map]

theorem holesOK_mem (n Bn Bd : ℕ) (bt : BT) (hs : List (Region × CTree))
    (h : holesOK n Bn Bd bt hs = true) :
    ∀ p ∈ hs, checkTree (dom2 n Bn Bd p.1) bt [] p.2 p.1 = true := by
  induction hs with
  | nil => intro p hp; simp at hp
  | cons q t ih =>
    have h' : (checkTree (dom2 n Bn Bd q.1) bt [] q.2 q.1 && holesOK n Bn Bd bt t) = true := h
    simp only [Bool.and_eq_true] at h'
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h'.1
    · exact ih h'.2 p hp

theorem dom2_mem (n Bn Bd : ℕ) (hBd : 0 < Bd) (H : Region) (d : List ℚ)
    (hm : Dom.Mem ⟨n, Bn, Bd, true⟩ d) (hr : InRegion H d)
    (hh : d.sum ≤ (Bn : ℚ) / Bd + d.headD 0 / 2) : (dom2 n Bn Bd H).Mem d := by
  obtain ⟨hl, hs, hpos, _⟩ := hm
  refine ⟨hl, hs, hpos, ?_⟩
  simp only [dom2, Bool.false_eq_true, if_false]
  cases H with
  | nil =>
    have := hr.length_eq
    simp at this
    have hd : d = [] := List.length_eq_zero_iff.1 this.symm
    subst hd
    simp only [List.sum_nil]
    positivity
  | cons p H' =>
    cases d with
    | nil => exact absurd hr.length_eq (by simp)
    | cons x d' =>
      have hp := (List.forall₂_cons.1 hr).1.2
      have hx : 0 < x := hpos x (by simp)
      simp only [List.headD_cons] at hh ⊢
      set u := p.2 with hu
      unfold QB.Up at hp
      have hxu : x ≤ (u.num : ℚ) / u.den := by
        split_ifs at hp with hs'
        · exact hp.le
        · exact hp
      have hden : 0 < u.den := by
        rcases Nat.eq_zero_or_pos u.den with h0 | h0
        · rw [h0] at hxu; simp at hxu; linarith
        · exact h0
      have hdenQ : (0 : ℚ) < u.den := by exact_mod_cast hden
      have hBdQ : (0 : ℚ) < Bd := by exact_mod_cast hBd
      have e : ((Nat.add (Nat.mul (Nat.mul 2 Bn) u.den) (Nat.mul Bd u.num) : ℕ) : ℚ) /
          ((Nat.mul (Nat.mul 2 Bd) u.den : ℕ) : ℚ) = (Bn : ℚ) / Bd + ((u.num : ℚ) / u.den) / 2 := by
        simp only [Nat.add_eq, Nat.mul_eq]
        push_cast
        field_simp
      rw [e]
      linarith

theorem holes_cov (n Bn Bd : ℕ) (hBd : 0 < Bd) (bt : BT) (hbt : btOK bt = true)
    (hs : List (Region × CTree)) (h : holesOK n Bn Bd bt hs = true) :
    ∀ H ∈ hs.map Prod.fst, Covered (SF Bn Bd) ⟨n, Bn, Bd, true⟩ H := by
  intro H hH
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hH
  have hc := chunk_sound _ bt hbt [] (by simp) p.2 p.1 (holesOK_mem n Bn Bd bt hs h p hp)
  intro d hm hr hh
  rw [map_recip_recip] at hh
  exact hc d (dom2_mem n Bn Bd hBd p.1 d hm hr hh) hr

end PinwheelDensity.ExactRange.Cover.FS
end


set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace PinwheelDensity.ExactRange.Cover.FS

def holes_m4F9I3b : List (Region × CTree) :=
  lHoles [0x7a]

end PinwheelDensity.ExactRange.Cover.FS

namespace PinwheelDensity.ExactRange.Cover

def chHoles_m4F9I3b : List Region :=
  [[((qT 13 100),(qF 53 400)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4))],
  [((qT 53 400),(qF 213 1600)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4))],
  [((qT 213 1600),(qF 107 800)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 11 142),(qF 1 4)),((qT 44 651),(qF 1 4)),((qT 4 57),(qF 1 4)),((qT 0 1),(qF 5 93))],
  [((qT 213 1600),(qF 107 800)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 4 63),(qF 1 4)),((qT 1 198),(qF 1 4)),((qT 5 93),(qF 1 4))],
  [((qT 107 800),(qF 27 200)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4))],
  [((qT 27 200),(qF 7 50)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4)),((qT 0 1),(qF 1 4))]]

end PinwheelDensity.ExactRange.Cover

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution :
    Covered (fun r : List ℚ => (r.map fun x => 1 / x).sum ≤ ((17 : ℕ) : ℚ) / ((20 : ℕ) : ℚ) + (r.map fun x => 1 / x).headD 0 / 2 → RatSchedulable r)
    ⟨9, 17, 20, true⟩
    [(⟨13, 100, true⟩, ⟨7, 50, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩)] := by
  have hbt : btOK certM4F9I3bAll = true := certOK_m4F9I3b_all
  refine chunk_sound_gen (FS.SF 17 20) (fun r h _ => h) _ certM4F9I3bAll hbt (FS.holes_m4F9I3b.map Prod.fst ++ chHoles_m4F9I3b) ?_
    (lTree [0xe349adbafcf331ab579f0b3c77d4a5d2cf1b70b8d163529f3d6d98f1d94ea74cd098f1b4c6ad3e7b6132e369955afced32af579ee98f78db63569f3b2e38d0634eaf3a0daed7e7ba63de34d8d4a7cf4d2add32b463c74d3a5d364767c6e51abd2dc2e365bb1e3628d2e9b6132e369957abcf0cfe35dbe9a9cf6ce67c7234c34f9d179aabf3cecb8eb6edf8dfa5439d596cf8eb7adf8dfa543a5f69c6fbc63c6c51a5d33456fc6cb1ab4b9d9e3728d6e98a731e38e954e9628d2e75e0b1e3558d3adcf635e3628d1e9a19b3e3418d3abcec51a7d3635e37da71cb4ab74db258f1a6c69d6e7b1af1bed38e5a55ba6c6bc6fb4e396956e9962b1e341be9a7cf635bb5f9ed92c78d3634eb73a2fb8e8835d8d7e75d958a7cf44de396955e74d8d4a7cf44de3a19b3e3418d3abcecf1df52974dd31ef1a6c6a53e7a6956e995a31e3a69d2e9b23b3e3728d5e9aa6b3e3aa6b3e3678dca35ba6fa94ba70b3c77d4a5d344763c73d2abd2c51a7cf5b663c75c667c6c37df439e46766b73d6d98f1d7299f1b8d73d0e745a5aadcf86c96c78ea6356b73db4ea73e1678efa94ba5b92c78dfa5439e073c7031ab539e866cf8d0634eaf3b1469f4bed38db75c6931a75ba689bc72d2abcf0d2a7d364767c6e51abd314e63c6c51a5cefb4e3a19b3e3418d3abcedbae381cf1b946b74d92d8f1cb4aaf4d4c6ad6e78a731e3628d2e77da71d0cd9f1a0c69d5e7a27b1e36dd71c34a9f4c0e78dca35ba6c96c78e5a557a6a6356b73c5398f1b146973bed38e866cf8d0634eaf3d13d8f1b6eb8e1a54fa6073c6e51add364b63c72d2abd3531ab5b9e29cc78d8a34b9e684c78ec75c6933bb479e89ec78db75c70d2a7d334263c72d2abcf039e3728d6e9b25b1e396955e9a98d5adcf14e63c6c51a5cf43863c6a33af5f9daa3539df69c743367c6831a7579e89ec78db75c70d2a7d3039e3728d6e9b25b1e396955e9a98d5adceeb8e371ae3a7cf14e63c6c51a5ceeb8e3a9a61a7cf5cfe345a5da9cedb1a75f9eb9ecb8e88f958d7e751be7a9ceeb2e38d9d8afceab2af539df69c743367c6831a7579db75c7039e3728d6e9b25b1e396955e9a98d5adcf2bde351c6da7cf14e63c6c51a5cefb4e3a19b3e3418d3abcedbae381cf1b946b74d92d8f1cb4aaf4d4c6ad6e78a731e3628d2e7962b2e3a1a61a7cf4b663c7733bb539d47bb6bf3caf78d873458d3e7a5b71aec6a54e749a59afcf4bee35a361635f9e56d9aa73d5359f1d6d98f1d34ab74e1678efa94ba5b92c78dfa5439e866cf8d0634eaf3b1469f4cd098f1b6eb8d2634eb74c34a9f4dced971a0d2dd5e78a731e3628d2e7678ea9acf8dba357a59e3a19b3e3418d3abcec51a7d2cf1b6eb8e1a54fa6684c78e5a5579da63569f3c2e58f1cf4aaf3c5398f1b146973a2f98f1b8eecb1a7cf3bbe3a5beaa9cf749d2c6bf3bed38e866cf8d0634eaf3d5359f1d6d98f1d34ab74c0e78d8a34fa5ca35ba6e76cb8d0696eaf3c5398f1b146973cd098f1d5359f1d0cd9f1b1469f4b6eb8e1a54fa52634eb74b3c75b663c74d2add364b63c76d3a9cf039e3628d3e9728d6e9b9db2e341a5babcf14e63c6c51a5cebce63c70bea0c6bf3cee36d4e7460f1a0d6dd7e7818d5a9cf4be63c6e39df539d17ec78d0796d8d3e7a5f71cadb354e7627d5655f9e786cf8df759ebf3a6cabd4e7678d9e37da71c34a9f4cd098f1cb4aaf3b4c6ad3e7678e866cf8d8a34fa50634eaf3a3058f1a4c69d5e795af1b8db3d3e765bb1e3628d2e9678d9e37da71c34a9f4cd098f1cb4aaf3b4c6ad3e7678e866cf8d8a34fa50634eaf3b2dd8f1b146974a2e78e86356af3a3198f1b0d71d3e766071dad7254e79a1db635f9d9e3678d9e37da71c34a9f4cd098f1cb4aaf3b4c6ad3e7a19b3e3418d3abcec51a7d28c163c6931a7579e56bc6e36cf4f9d96ec78d8a34ba59e3678d9e37da71c34a9f4cd098f1cb4aaf3b4c6ad3e7a19b3e3418d3abcec51a7d28c163c6931a7579e56bc6e36cf4f9d96ec78d8a34ba59e3c2cf1df52974b7258f1bf4a873b6eb8e1a54fa6866cf8d0634eaf3b1469f4a3058f1a4c69d5e795af1b8db3d3e78a731e3628d2e7678f0b3c77d4a5d2dc963c6fd2a1cedbae386953e9a19b3e3418d3abcec51a7d28c163c6931a7579e56bc6e36cf4f9e29cc78d8a34b9db95c6fb5b95f9d9676ea73b7298f1d902ab1afce935c3539e592c78ee6b76bf3c74aa73c3258f1badaf57e7ad9dda9cebcee3a5a60a9ce8bee35d958a7cebcee34d957a9ceb33af5f9d78fc6e31a75f9d2655ea73d71d971a0cabd3e76d971c0f35d7e7a19dda9cf5ca63c6c35bb5b9ec6acb8e4634ebf3d54ea73c8c6ad5e7b1d33e34dceda9cf4b1a95f9ec66df8db89718d6e7966b1e379a5babcf6b2ab639ed95c77b1a95b9e07ccf8d66d46bf3a3ca8426395b50e7424db67439d0e581e6563439d86dae873,
    0x655e9f3d7298f1b0d6ed6e7b1ab2e3918d3afcf433bb539eb94c78dea35b9d994c78e1a54ba606776a73b746b73d8d78f0b3c77d4a5d2e51add313e63c6d31ab4b9ea9acf8e866cf8d8a34fa5970c78d26b6ebf3ccc6ad5e7aa6b1e3598d3abcf8596ec78d8a34ba70b2dd8f1b146974d8d78d9e3728d6e9a26f1c34a9f4d8d78d9e3728d6e9a26f1c34a9f4d8d78d9e3728d6e9a26f1c34a9f4db09971b4caad7e769957abcf635e3678dca35ba689bc70d2a7d36b6e3919dbabcf445bec6bf3b6c98f1badf057e7b9a5fabcf6c2e3b1be1afcf2d2abcf8596ec78d8a34ba677ac78d86976af3c1273b1afcf3bd65c7538c75f9ee6566af3b2e38d0634eaf3a0daed7e7c2cf1df52974d5359f1d0cd9f1b1469f4d5359f1d0cd9f1b1469f4d5359f1d0cd9f1b1469f4d5359f1d0cd9f1b1469f4d5359f1d0cd9f1b1469f4d5359f1d0cd9f1b1469f4d92dbf1ccdf0d7e789957abcf637e37d8d4abcf635bb5f9ea9acf8e866cf8d8a34fa70b3c77d4a5d344763c6c51a7cf5b76fc6fd2a1cf43367c6c51a7d3859e3bea52e9a23b1e3628d3e7ade71d34aaf4d6ddbf1bf4a873d0cd9f1b1469f4d4ed9f1d4d6ed7e7b98d5abcf04e63c6c32ab5f9dca3579ea9acf8e866cf8d8a34fa6a9acf8e866cf8d8a34fa6a9acf8e866cf8d8a34fa6c6ecf8dc759ebf3c6cabd5e7b1bb1e39256b635f9d7655aaf3d8ddbf1decac55e7919b1becabf3d8dd971a91b0b1afcf5b1ab579ec96cf8d47bb6bf3a6c69d5e7aa6b3e3a19b3e3628d3e9aa6b3e3a19b3e3628d3e9aa6b3e3a19b3e3628d3e9b9db3e3b1931bacabf3dacac55e7864f1db4abf3d4c6ad5e7b9db2e341a5babce848cac6bf3c2e58f1c8e31d7e79e955e7aa6b3e3a19b3e3628d3e9aa6b3e3a19b3e3628d3e9aa6b3e3a19b3e3628d3e9464f1d0df0d7e7b19dbabce8b963c7640aac6bf3bac6a55e7460b1e3498d3abceb33af5f9d173c703acf5f9e86356af3e1a19b3e3628d3e9c343367c6c51a7d386866cf8d8a34fa5990c78e3696abf3a4cecd5e766471b0fb7d7e771957abcf031e36e8d5e7718d3afcecb863c6935b75f9e66356af3e1678efa94ba70b3c77d4a5d3859e3bea52e9c2cf1df52974d1378e1a54fa70b3c77d4a5d344de386953e9b6132e369955afced32af579f0b3c77d4a5d344de386953e9b5b71c8cedd5e7a22df635f9db64c78dd6f82bf3dcd2fd5e7b6171d8df0d7e796955e7c2cf1df52974cef58f1b0d2ed5e7824e7635f9e77acb8ea718ebf3dccacd5e765c71a0c69d5e741b5dafcf5ca63c7033bb539ea9ac78d6634eaf3b0d6ed6e79de32e3619d7afcf8668adf8d9e3728d6e9ba63de395f71b3c6e51add37d4a5d2fbc63c6fb4e3668d4e9678dca35ba596ec78eda55f9d8a34ba6674cb8d8a3479e89bc72d2abcf0d2a7d3635e3628d1e9a19b3e3418d3abcec51a7d354d67c754d67c754d67c754d67c7859e3bea52e9aa6b3e3b23b3e3668d4e7a9db3e3a9addafcf731ab579e09cc78d86556bf3b946af3d8ddbf1c8cd8df655f9ef6562af3d8df8ec6b76bf3bec6a55e7aa6b3e3aa6b3e3aa6b3e3c2cf1df52974d5359f1d91d9f1b346a73d4ed9f1d4d6ed7e7b98d5abcf04e63c6c32ab5f9dca3579ec6edf8e466c6fb2afcf7b2b1579ec6fc7635bb5f9df6352af3d5359f1d5359f1d5359f1e1678efa94ba6a9acf8ec8ecf8d9a3539ea76cf8ea6b76bf3dcc6ad5e782731e361955afcee51abcf6376fc7233637d957e7bd958abcf637e3b1addafcefb1a9579eb94cf8dc6b9e873a2d2d56e7ae333e361befa1cf233b35b9ea9acf8ec96df8e2655eaf3ccdf0d7e7aa6b3e3b25b3e34d8d3abcea3ddb5f9e88ec78d8a34f9eb6edf8dfa5439e193c76d2afcf531ab579ea9ac78d6634eaf3a3058f1accebd7e7464f1d0df0d7e7a19b3e3628d3e965c31e349adbafcf331ab579ee98f78db85c6fd2a3d374c7bc6dc2e37e951e9ba63de36e171bf4a8f4cef58f1b0d2ed5e7824e7635f9e77acb8ea718ebf3dccacd5e7a19b3e3418d3abcecb763c6c51a5d2cb8e3998d5abce836bb5f9eb8ecb8d0655e9f3c4f98f1b4c6ad2e79de32e3619d7afcf86c6bc785f78c78d8a34ba6c6bc6cf1b946b74cd15bf1b2c6ad2e76e171b8c69d7e7458d4a7cf5bd6fc6fd2a1d2eb1a95b9ec6bc6cf1b946b74ab2d9f1d94ea74d6f5bf1bf4a874cd15bf1b2c6ad2e76e171b8c69d7e77da71c34a9f4cd098f1cb4aaf3b4c6ad3e7a19b3e3418d3abcec51a7d354d67c743367c6c51a7d2cb863c6935b75f9e66356af3b70b8d96ec78d8a34ba5971c6831a7579d06d76bf3b3c6fb4e37e951e9ae437e3a69d2e7b1af1bed38e5a55ba6d92c78d3634eb73a3198f1c0eb3d7e746331e3718d3afcec35c74f9e89bc72d2abcf6ce67c6d32ab5f9e469869f3d1378d9e3bea52e9c30b9e39e9d2e9adb31e3b29d4e9a19b3e3628d3e965c31,
    0xa74ba657dc78559ecb8e3a557a58a34ba6b7adf8dfa543a5d6352b73c5398f1bed38dfa547a636356af3cae19f1b2c6ad1e775971aacabd4e7c314e63c7635e3628d1e97de71bf4a874ab3d971b746b74b146974cf1f8e9a74ba657dc7635e3567b2e38e955e9628d2e9adeb7e37e950e9758d4adcf14e63c6fb4e37e951e98d8d5abcf2b867c6cb1ab479dd65c6ab2af539f0c5398f1d8d78d8a347a5f79c6fd2a1d2acf65c6dd1add2c51a5d33c7e3a69d2e995f71d8d78d59ecb8e3a557a58a34ba6b7adf8dfa543a5d6352b73c5398f1bed38dfa547a636356af3cae19f1b2c6ad1e775971aacabd4e7c314e63c7635e3628d1e97de71bf4a874ab3d971b746b74b146974cf1f8e9a74ba657dc7635e3567b2e38e955e9628d2e9adeb7e37e950e9758d4adcf14e63c6fb4e37e951e98d8d5abcf2b867c6cb1ab479dd65c6ab2af539f0c5398f1d8d78d8a347a5f79c6fd2a1d2acf65c6dd1add2c51a5d33c7e3a69d2e995f71d8d78d59ecb8e3a557a58a34ba6b7adf8dfa543a5d6352b73c5398f1bed38dfa547a636356af3cae19f1b2c6ad1e775971aacabd4e7c314e63c7635e3628d1e97de71bf4a874ab3d971b746b74b146974cafb8f0ab3d971c74aaf4b146974d6f5bf1bf4a874bac6a56e789f31e3567b2e3b1af1b1468f4b33d8f1cf4ab74cf1f8e9a74ba67a747a6b90df8daa357a69a74b9e29cc78df69c6fd2a3d31b1ab579e570cf8d963568f3bacb8d5655ea73caf58f1b8eb3d7e771d55634f9e57acb8e085658d7e761cd1634f9e57bc6934b35f9d471b69f3d8d78d59ecb8dba35ba70e1567b2e38e955e9628d2e9adeb7e37e950e9758d4adcefb4e38d8d5abceacf65c7635e3628d1e99e3f1d34e974d721bf1b546af4d34e973cae19f1b2c6ad1e7a5b71aec6a54e7962b3e341be9a7ce83edf5f9e58ac78ec6b76bf3d8d72d3e7b1af1ab3d971b746b74e1c2acf65c71d2abd2c51a5d35bd6fc6fd2a1d2eb1a95b9df69c71b1ab579d59ecb8ec6bc6c51a3d33c7e3a69d2e9ae437e36a8d5e9a69d2e795c33e3658d5a3cf4b6e35d8d4a9cf2c565c7434c34f9e07396bf3dd2dbf1d102ab1afceb34bf4f9e27cc78ec6bc6c51a3d2fbce37e950e965bb1e3b6957e7567b2e36e8d6e9c2acf65c6c51a5d33c7e3a69d2e989f31e3698d5a5cf5bd6fc6fd2a1d2eb1a95b9e570cf8d963568f3bed38e36356af3d2fb8e56d9aa73c4f98f1d8d78d8a347a5f79c6fd2a1d2acf65c6dd1add38559ecb8d8a34ba678fc74d3a5d313e63c6d31ab4b9eb7adf8dfa543a5d6352b73cae19f1b2c6ad1e77da71c6c6ad5e7a5f71cadb354e7962f1db4abf3c8ceed3e7c3635e39e3f1d34e974b2dd8f1db4eaf3b146974bed38e36356af3d2f98f1b8e77d4e745b71d0e69b1a7cf043b6c6bf3a2fd8f1a0f2db1a7ce848cac6bf3aef18f1c0eecb1a7cf2b567c6cd1a7ce847c6c6bf3caf59f1b0f35d7e7499dba7cf86c6bc6fbf63c6dd1add32b867c6acf65c71d2abd35bd6fc6fd2a1d2eb1a95b9d96ec78eda7579d8a34ba5f69c71b1ab579e97cc78dc73bea73e1b1af1cf1f8e9a74ba596ec78eda7579d8a34ba5f69c71b1ab579e97cc78dc73bea73b2dd8f1d8d78d8a347a678fc74d3a5d2fb4e38d8d5abcedcae3659dba9cecb763c7635e3628d1e99e3f1d34e974bed38e36356af3b72b8d9676ea73a2c78d96556bf3a8e68b1a7cf6ce6fc70d2a5cf2c967c7731af4f9e86f86bf3e1b1af1cf1f8e9a74ba596ec78eda7579d8a34ba5f69c71b1ab579e97cc78dc73bea73d8d78f0ab3d971b146974d6f5bf1bf4a874bac6a56e79e3f1d34e974bed38e36356af3ceef8e96faaa73d8d78f0ab3d971b146974d6f5bf1bf4a874bac6a56e79e3f1d34e974bed38e36356af3ceef8e96faaa73cad78d6675ebf3b8db3d3e745f71aecac53e7a20d7635f9f0d8d78e78fc74d3a5d2cb763c76d3abcec51a5d2fb4e38d8d5abcf4be63c6e39df539f0d8d78e78fc74d3a5d2cb763c76d3abcec51a5d2fb4e38d8d5abcf4be63c6e39df539f0d8d78e78fc74d3a5d2cb763c76d3abcec51a5d2fb4e38d8d5abcf4be63c6e39df539d19dc6c46c2c6bf3d2cad53e795cb1e341adbafcf032b34f9d17cc78dc77a6bf3b8eecb1a7ce8ce63c7044bac6bf3b0eaab1a7ce8c663c703acf5f9d86b8e9f3a31b8e471be9f3a31b8d2676e9f3c8e31d7e7b64b1e34d8d3adcf6ce65c6e31a75f9dc63569f3b70b8d78fc6932af539db85c6bc7e349957a9cedc2e35e3f1a4cabd4e76e171af1f8d2655ea73af118f1c0ef4d7e7a1ae5a7cf6c963c69b1a75b9d789c7438c75f9d363529f3b70b8d78fc6932af539ed9cc78d0676e9f3a0daed7e7b6733e369955afcf234c34f9db65c6c33af5f9ed9cdf8e1a54b9de64c78dca35ba5779c7038df4f9ed9ccb8dc63569f3a106ab1afcedb2e341bdfafcf033bb4f9eb8ecb8d0,
    0xb546af4b7378d96ec78eda7579d8a34ba6777c74b7d5539ee93a58d7e781cf1b33d8f1d8d78d8a347a6073c6e51add314e63c6d51abd2c51a5d386c6bc714e63c6dcde3bea51e965bb1e3b6957e7b1af1b1468f4d6f5bf1bf4a874bac6a56e781cf1b946b74b1469f4af398f1c2fa831afcf3b8db539d183c6835b75f9e06356a73d8d78f0d2f99f1b146974d6f5bf1bf4a874bac6a56e77da71c6c6ad5e779931e3728d6e96d8d5a7cf4be63c6e39df539d89f55957e79e1b3e37dd67afce9b2af539d9e3621f1b7378e3a557a6b7adf8dfa543a596ec78eda7579d8a34ba59e3621f1b7378e3a557a6b7adf8dfa543a596ec78eda7579d8a34ba5981c76b5c9539e6876d8d7e7678ec6bc6c43e3728d6e96e6f1c74aaf4d6f5bf1bf4a874b2dd8f1db4eaf3b146974b3c6c43e3b1af1b1468f4b7378e3a557a596ec78eda7579d8a34ba59e36e6f1b2dd8f1db4eaf3b146974b7098f1b3c6d51abd2dcde365bb1e3b69d5e7628d2e96e571bed6e57e7659dba9cedca63c7640aac6bf3a4d70d4e7964b1e3b9addafcf1d2a9cf0c963c6eb6bd5f9eb6776a73d8d78d96ec78ec6bc6c51a3d35bd6fc6fd2a1d2eb1a95b9df69c71b1ab579de64c78dca35ba5b63569f3af3b8e96982a73accebd7e789f31e3698d5a5cebc7e3718d3afce932af539db65c703cd75f9d96ec78ec6bc6c51a3d2fb4e38d8d5abcedc2e3718d3afcf44f63c744f63c74be67c6dd1add2c51a5d2fb4e38d8d5abcecb763c6dcae3659dba9cefb5b95f9ec6bc6c51a3d2bc7e3718d3afce932af539e89ec78ec6bc6c51a3d38697ccf8e3a557a6570c78d163528f4d6f5bf1bf4a874bac6a56e76e171b8c69d7e7ae437e36a8d5e9a69d2e7c34be67c70c963c6eb6bd5f9ec6bc6c51a3d313e63c6d31ab4b9eca7579eb64c78d963568f3b70b8dc634ebf3d721bf1b546af4d34e974b3318f1d34e8f4b33d8f1e19a631e3667b1e39e9d1e9628d2e966071cd0edb1afcf6b5c9539f0d8d78eca7579e769c69b1a75ba5963568f3a90b8d67f858d4e7adfb2e34a0e763539f0c4f98f1d94eaf3b4c6ad2e7b1d71b546a73c4f98f1b70b8dfa547a5c634ebf3d6f5bf1bf4a874cae18f1a2c6a51e9c2ccf63c6c51a5d2dc2e3718d3afcf5bd6fc6fd2a1d2fb4e38d8d5abcedbae38e954e96a8d5e9678f0b7098f1bf4a974d94ea74b10f8d8a34ba5e64c78db634ebf3b946b74db258f1a6c6a53e74d8d3adcf44f63c74be67c6dd1add3635e3628d1e9c3635e3a5f33e3558d4a9d2ccf63c73d2add2c51a5d334c63c70b1ab53a6c75c6d51a9d35bd6fc6fd2a1d2eb1a95b9f0e1a27b1e3a5f33e36e8d6e98e955e9b1af1b1468f4c4f98f1b4c6ad2e7b29d5e7ae437e36a8d5e9a69d2e78a731e37da71bf4a8f4c6c6ad5e795c33e3658d5a3cf8629cc78ec6bc6c51a3d2fbce37e950e9a5f33e36e8d6e9628d2e995f71d2f99f1b146974d8d78d8a347a6b7adf8dfa543a5d6352b73cd318f1c2c6ad4e9c34be67c744f63c74be67c6dd1add2ccf63c73d2add33c7e3a69d2e99e9d1e9b1af1b1468f4c4f98f1b4c6ad2e7b29d5e7ae437e36a8d5e9a69d2e78a731e37da71bf4a8f4c6c6ad5e795c33e3658d5a3cf2bee38a731e3a5f33e36e8d6e9628d2e989f31e3698d5a5cf2c167c7331af479e57dc72bae3628d2e989f31e3698d5a5cf2c167c7331af479db75c72bae3628d2e989f31e3698d5a5cf2c167c7331af479d99ec78eb95c6d51abd32c167c7331af479dd85c6cb1ab4b9eb8edf8d8759ebf3c4cacd3e795f71caeb8d8a34ba6582cf8e6635e8f3cafb8e575c6c51a5d32c167c7331af479eb7edf8e075558d3e7422df635f9ed6ccb8eb635e973d71d9f1a8cedd3e7519d7afcf4b963c6e32b34b9eb7ecf8e87d458d7e7999dda7cf2bee395d71b146974c4f98f1b4c6ad2e7960b3e3998d7a3cf2bee395d71b146974c4f98f1b4c6ad2e7960b3e3998d7a3ceec8e3b9ae5a7cf447cac6bf3cafb8e575c6c51a5d313e63c6d31ab4b9e582cf8e6635e8f3cafb8e575c6c51a5d313e63c6d31ab4b9e582cf8e6635e8f3d6fd8f1b10edb1afcf534c34f9dd71c6db1a75f9dc6b8e9f3db159f1b0d2fd3e781c63afcf2c7e341eedafcf036cf4f9e27cc78e97ccf8dba35ba6582cf8e6635e8f3d73d971a8df3d4e795f71caeb8d8a34ba627cc78da6356973cb059f1ccc6bd1e7a1c31e395d71b146974c4f98f1b4c6ad2e7960b3e3998d7a3cf2b7e341dd7634f9d08d858d7e795f71caeb8d8a34ba627cc78da6356973cb059f1ccc6bd1e795f71caeb8d8a34ba627cc78da6356973cb059f1ccc6bd1e7963b1e3820d7635f9e871be9f3cb2d8f1dcd2dd7e7b1cd3634f9e56ec78d479aebf3a8f2db1a7cf2c765c7237d74f9e46f86bf3cad59f1b0caad7e7668d3e7c344f63c7635e3628d1e97de71bf4a874ab3d971b746b74b146974cf1f8e9,
    0x6ec78eda7579daa35ba6e96df8ee96df8d96ec78eda7579daa35ba576fc6cb9c95f9df7fad8d2e7b24b7e3458d4a3cebcb63c6db7d94b9ea718ebf3e189f31e3b29d5e7c313e63c7653abcf8627cc78eca7579f0c4f98f1d94eaf3a3358f1a8f76d7e7b9d59634b9d994c78e5a55b9ed63c76d2afcf0b4c34b9e362c78dc67768f3a3378dd6da2973ccdf0d7e7c313e63c7653abcf8627cc78eca7579e58ecf8ef656e973e189f31e3b29d5e78dbf1bd069b2a3cf2bf65c75b4c54b9ea6b76bf3bb138ec7bbebf3c4eedb1a5cf8627cc78eca7579f0c4f98f1d94eaf3e189f31e3b29d5e776431e369d67afcf1b8a0c6973e189f31e3b29d5e7c313e63c7653abceecce36de5e634b9ee696ebf3baf38df755d8d2e765b5eafceecc63c70b8c75f9d77d958d2e78e5f1a4e37d1e7967b3e36d8d5a5cedb1a75f9d994c78e5a55b9ec6adf8d86556bf3d8c6bd2e78a1f1b4c6ad1e7b6737e3599d7afcf0d2a5cebcbe3619d7afcea38df4b9ec6bc6db2e3a19dda9cebcbe351c6fa5cf3bce391ddb634f9e477a6bf3af1d8f1a0defd7e7819dda7cf553a9cf63d65c71bf63c68b1a9539f0cae59f1bf4a974a2c6a53e75e5f1a8e37d2e7b1eb7e3a1ab3e3768d6e9b24b3e37e950e9c31bf63c6fd2a5d28b1a9539f0cae59f1bf4a974a2c6a53e7b1eb7e3a1ab3e3768d6e9b24b3e37e950e98dfb1e3458d4a9cf2b967c68b1a94f9d96ec78eda7579d8a34ba6c6bc764de38e955e9c2cf1df52974b546af4d8d78e37ec78d16352a73a2c6957e7c343567c73d3a7d3231a75f9e868c78e1a54f9d46556b73a7278d393c71bf63c68b1a9539d1634abf3a7278f0c6fd8f1a2c6a54e79a133e3728d6e7828d7e7b1af1d94eaf3b1468f4a7278d96ec78eda55f9eda7579e56daa973b346af4c0f78e66acb8d8a34fa6875c72b6d54b9ec9bc743567c7231a75f9ec66cf8e8634ebf3d0eb8d8a34ba6ca7579ec9bc733565c7051afd344367c7232ab5f9e875c6c51a5d2d31ab539e895c6d31ab4f9dea35b9d994c78e1a54ba637ec78d96ec78d8a34ba6572cf8e86acf8dda35ba59e3bea52e9728d6e9a1ab3e3678efa94ba6c66cf8e8634ebf3c0f78e37ec78dfa54ba59e3bea52e9698d5a9cef51adcf635e36e171b8c69d7e7a1cb1e391955afcf03be395cb3e37e952e9678efa94ba5ca35ba5a63569f3c1158f1bad2bd7e775a5eabcf1b763c7351afcf635e3c34c6e3628d3e9668d4e9b1af1b3c6cb763c6c51a5d364d6fc6fd2a1cefd1afced51abcf635e3c34c6e3628d3e9668d4e9c2cf1df52974b546af4d8d78f0d31b8d8a34fa59a353a70b3c77d4a5d2d51abd3635e3c34c6e3628d3e9668d4e9c2cf1df52974b546af4d7299f1b8d73d0e745a5aadcf5c667c6c37df439e46766b73b7158f1bf4a873d4cabd6e7b1af1d8d78d9e3728d6e96a8d5e96e171b8c69d7e7c32b967c6fd2a5d2fd1afd28b1a94f9d887c6cf1b546af4b2dd8f1bcc98f1b946b74b6c69d7e7b1af1b1468f4b70b8dc634ebf3e17db71b146974d8d78e582cf8d9a353a59a34f9ed92c78d3634eb73db39971b8c69d7e7718d5a7cef3263c6dc2e37e951e9420d5635f9d78ec78d06f7ebf3af1d8f1bf46bf4c0ceed3e7b1ab2e38dfb1e37e952e95e3b1e3819dda7ce8b1a55f9e36ec78e6a35f9e570cf8ed92c78d3634eb73b3318f1d34e8f4d2e58f1db258f1a6c69d6e766631e3a69d1e9b6737e3599d7afcf0d2a5cedc2e3718d3afcf13e63c76c963c69b1a75b9db85c6e31a75f9e582cf8e768cf8d2634eb74ab3d971b6c69d7e795f71bed38d9a353a636356af3db258f1b3c6d51abd2e51add313e63c6d31ab4b9e674cb8d8a3479d96ec78eda55f9eda7579ec6bc6c51a3d3653abcecb763c72b967c68b1a94f9dfa35fa5393c77c3c8c6b73c6fd8f1a2c6957e795b6aa5cf5ca63c6c35bb5b9d9e3b1af1e189f31e36e6f1df528f4e1b1af1d94eaf3b1468f4b70b8dc634ebf3a2c6a53e7adeb7e37e950e9758d4adcec43e3728d6e9628d2e9678ec6bc6c43e3728d6e9adeb7e37e950e965bb1e3b69d5e7628d2e9b6737e386952e7621f1b70b8d163529f3d7199f1b0df7d0e7919d9adcec43e36e171a2c6a53e7ae533e371ae7a1ce8b4b55b9db85c6f3263c6e51add2db1ab4f9e19fc6bb7d3539d179aabf3bcc98f1b3c6d51abd35bd6fc6fd2a1d314e63c6dcde3bea51e9b1af1b1468f4b10f8dca35ba58a34ba59e35e0b1e3558d3adcf039e3818d5a9ceccf63c7635e3628d1e9621f1b946b74c5398f1b546af4b146974e1667b1e3a27b1e38a731e3628d2e76a8d5e98a731e3a5b31e3b99dda9cea3ddb5f9dc90c78d765668f3b9218f1ccd31d1e781cf1b946b74b1469f4d2fb8d68d858d7e795b66a9cedc263c6cf1b546af4d6f5bf1bf4a874b33d8f1b10f8dca35ba6c6bc6c51a3d314e63c6d51abd2c51a5d2dc263c6cf1,
    0xabcaa72a7ca972a125af1a0d5971a0d5971a0d58f1bf4a8f4b1469f4b346b74e141ab1e3628d3e982732e3aa9d5e7c304ee37e953e9718d5abce8496bc77d4a3ce8356dc68b1a94f9e9a753a70e1424b6e37e952e9628d5e9424b6e3422b1e37e951e9628d3e942031e3422b1e37e952e941ab6e3458d4a7cf4d3a9d38508ac78dfa54ba6c86cf8d9a3579f0a0d5b71a1018f1a0c69d6e781e71c34aa74c13b8dc6356af3b146a74d90d9f1b346af3a125b71bf4a974db4eb73c139971aec6ad2e7aa9d5e786631e3628d2e78e956e98e3f1d10acb2a5cf036e341ab2e37e952e9867b1e382732e3b1ab1e3b99ddabcf7b1b14b9e566c78daa3579ec92cf8dfa543a508adb8eca35f9d8a353a609ccb8e198c78e3a55ba58a34b9e38fc7442b2ca973d0e58f1b4c6ad3e7b29d5e75e5f1a8e37d2e75e3b1e3819dda7cf04563c6cb763c6c51a5d2eb4bd579f0b2dd8f1b146974b9218f1b6cb8e079aebf3d0ceed4e7b1ab2e3918d3afcf14e63c6cb763c70cfe35dbe9a9ce8bcd55f9f0c4f98f1d94eaf3b4c6ad2e7c333a65c71d2abd2c51a3cf86c6bc7653abcec51a3d364963c7635e3b29d5e781f71c2c69d7e7858d6a3cf1c7e381ab1b2cabf3d10acb2a5cf635e3c314e63c7635e3628d1e965bb1e3b6957e7628d2e9b1af1af398f1cee36d4e785f50635f9e592c78ee6b76bf3c74aa73d8d78e192c78eb6776a73badaf57e7b1af1b3038ed6b92a73cd0edb1afcf44f63c714e63c6d51abd3635e3628d1e9a27b1e38a731e36a8d5e9b1af1b1468f4a90b8e582cf8e6635e8f3c5398f1cb059f1ccc6bd1e78a731e3960b3e3998d7a3cf14e63c72c167c7331af479eb7edf8e075558d3e7422df635f9eb7ecf8e87d458d7e7999dda7cf14e63c72c167c7331af479ed8acf8d8697e9f3c0e31d7e7963f1a0f76d7e781b67a7cf14e63c72c167c7331af479e58ecb8e46fae9f3c8df0d7e795ab3e361955afcecd1a7cf44f63c714e63c6d51abd3635e3628d1e9a27b1e38a731e36a8d5e9b1af1b1468f4d13d8f1c5398f1b546af4d8d78d8a347a689ec78e29cc78daa357a6c6bc6c51a3d344f63c714e63c6d51abd3635e3628d1e9a27b1e38a731e36a8d5e9b1af1b1468f4caf58f1b8eb3d7e771d55634f9e57acb8e085658d7e761cd1634f9e57bc6934b35f9d471b69f3d13d8f1c5398f1b546af4d8d78d8a347a658acf8d06fa69f3a0fb7d7e7962b1e3b1addafcf635cb4f9e89ec78e29cc78daa357a6c6bc6c51a3d32c565c7434c34f9e07396bf3dd2dbf1d102ab1afceb34bf4f9e89ec78e29cc78daa357a6c6bc6c51a3d28bf63c683cb6c69f3a1232b1afcebbc63c703bb2c69f3a11f1b1afcf5c765c6832af4f9f0e165bb1e3b69d5e7628d2e9962f1c8ceed3e7b6957e7c38596ec78eda7579d8a34ba516dc7439a6c69f3c10edb1afcf2bd67c6c3cd75f9d2676e9f3e1c2cb763c76d3abcec51a5d3870b2dd8f1db4eaf3b146974a33b8d88d858d7e7a595aa7ce8c6e391c6fa7cf238c75f9f0e165bb1e3b69d5e7628d2e9c38596ec78eda7579d8a34ba70e165bb1e3b69d5e7628d2e945f31e371de9afcee3bb2c69f3e1c2cb763c76d3abcec51a5d28bee35d958a7cf441aec6bf3cad78d6675ebf3b8db3d3e795cb1e381959a7ce835b75f9ec6bc7635e35e771d2d3054e766071cd0edb1afcf6b5c9539ec6bc6bcee3a5a60a9cf635e36e531e349ae1a9ce8b1e351cd1634f9d96556bf3a3198f1c0eb3d7e761ae3a7ce8ce63c6c3aaac69f3c112eb1afcf6ce65c6e31a75f9dc63569f3d8d78d78fc6932af539e19fc68bcd55f9d779c7038df4f9d083558d7e7867f1aed38eaa74f9d8675ebf3e1b1af1d94eaf3d925bf1b8c69d7e7458d4a3cf870d13d8f1cf1f8d0634eb74d721bf1c5398f1c74aa74b546af4b2dd8f1db4abf3db4eaf3cce9971b1468f3d8d78d8a347a627cc78da6356973b0f78d4676e9f3d94eaf3e1b1af1d94eaf3e1b1af1d94eaf3d9258f1d4c6bd1e7b6957e7c3635e3b29d5e7c3635e3b29d5e7c3635e3b29d5e78e5f1b6c69d7e749c6fa3cf1cb63c743cc2c68f3c0e31d7e7c3635e3b29d5e78a1f1b4c6ad1e7c3635e3b29d5e78e0f1d34e8f3a8cebd7e78dbf1d4d6ed7e77a0d365479e362c78d86556bf3b8ceed1e7b24b7e3718d3afce8b1a9479ee96df8ee96df8d9])
    _ (by decide +kernel)
  intro H hH
  rcases List.mem_append.1 hH with h | h
  · exact FS.holes_cov 9 17 20 (by norm_num) certM4F9I3bAll hbt FS.holes_m4F9I3b (by decide +kernel) H h
  · simp only [chHoles_m4F9I3b, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [coverF_m4F9I3b_c55, coverF_m4F9I3b_c69, coverF_m4F9I3b_c71, coverF_m4F9I3b_c89, coverF_m4F9I3b_c125, coverF_m4F9I3b_c311]
