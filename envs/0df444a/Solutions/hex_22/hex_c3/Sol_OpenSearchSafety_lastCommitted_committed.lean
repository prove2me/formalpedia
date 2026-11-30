-- Prove2me | solution 1 for OpenSearchSafety.lastCommitted_committed
-- status  : ACCEPTED   (prove)
-- author  : @pitimespi
-- created : 2026-11-01T00:56:05.341173+00:00
-- url     : https://prove2.me/submissions/8ce6642d-6c3c-4344-9fa8-b84ca665c19e

import Definitions.hex_52.hex_e8.Def_OpenSearchSafety
import Theorems.hex_77.hex_31.Thm_OpenSearchSafety_inv_init
import Theorems.hex_5c.hex_fd.Thm_OpenSearchSafety_inv_bootstrap
import Theorems.hex_ca.hex_35.Thm_OpenSearchSafety_inv_startJoin
import Theorems.hex_10.hex_09.Thm_OpenSearchSafety_inv_join
import Theorems.hex_54.hex_f7.Thm_OpenSearchSafety_inv_clientValue
import Theorems.hex_6d.hex_26.Thm_OpenSearchSafety_inv_publish
import Theorems.hex_be.hex_d3.Thm_OpenSearchSafety_inv_respond
import Theorems.hex_e6.hex_9f.Thm_OpenSearchSafety_inv_commit
import Theorems.hex_fa.hex_ee.Thm_OpenSearchSafety_inv_restart
import Theorems.hex_34.hex_8d.Thm_OpenSearchSafety_inv_restartAny
import Theorems.hex_17.hex_ec.Thm_OpenSearchSafety_inv_descends_key
import Theorems.hex_6f.hex_15.Thm_OpenSearchSafety_inv_committed_published
import Theorems.hex_28.hex_17.Thm_OpenSearchSafety_inv_won_of_electionWon
import Theorems.hex_66.hex_10.Thm_OpenSearchSafety_inv_pub_lcc
import Theorems.hex_cc.hex_33.Thm_OpenSearchSafety_inv_leader_completeness
import Theorems.hex_fb.hex_53.Thm_OpenSearchSafety_inv_committed_comparable
import Theorems.hex_fa.hex_b5.Thm_OpenSearchSafety_reachable_inv

open OpenSearchCoordination OpenSearchSafety

/-- **Committed configurations are committed.** The last committed configuration of every cluster-manager-eligible
node is empty (not bootstrapped), a bootstrap configuration, or the accepted configuration of a committed
publication. -/
theorem solution {V : Type} (P : Params) (hP : P.InitCompatible)
    (hes : P.strategy = ElectionStrategy.DEFAULT_INSTANCE) (W : Cluster V) (hW : Reachable P W)
    (n : NodeId) (hn : P.eligible n = true) :
    (W.node n).lastCommittedConfiguration = VotingConfiguration.EMPTY_CONFIG ∨
    P.initConfs (W.node n).lastCommittedConfiguration ∨
    ∃ src s pt pv, W.sent (.publishRequest src s pt pv) ∧ Committed W s.term s.version ∧
      s.lastAcceptedConfiguration = (W.node n).lastCommittedConfiguration := by
  have hinv := reachable_inv P hP hes W hW
  rcases hinv.accepted_realizes n hn with ⟨-, h0, -⟩ | ⟨-, -, hX⟩ |
      ⟨src, s, pt, pv, hs, h1, h2, -, h4 | ⟨h4, hc⟩⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl hX)
  · rcases inv_pub_lcc P W hinv src s pt pv hs with h | ⟨src', s', pt', pv', hs', hc', he⟩
    · rw [h4]; exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨src', s', pt', pv', hs', hc', he.trans h4.symm⟩)
  · exact Or.inr (Or.inr ⟨src, s, pt, pv, hs, by rw [h1, h2]; exact hc, h4.symm⟩)
